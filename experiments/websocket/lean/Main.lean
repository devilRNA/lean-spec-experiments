import Lean.Data.Json
import WsCore
import WsCore.Mutants
/-!
# wscore：把 Lean 模型作为可执行的判定基准（oracle）

  wscore step      [--model M] [--max N]   stdin: [{state, event}]      → [{state, effects}]
  wscore trace     [--model M] [--max N]   stdin: [[event...]]          → [[{event,state,effects,violations}]]
  wscore explore   [--model M] [--max N]   BFS 可达状态、最短路径、全部边（含是否违反环境前提）
  wscore table     [--model M] [--max N]   定义域 8(N+1) 个状态 × 6 事件的全部转换
  wscore checklog  [--model M]             stdin: [{type}] 运行日志 → 逐步检查环境前提
  wscore gen-ts    [--max N]               生成 TypeScript 转换表
  wscore matrix                            变异体 × 性质矩阵
-/
open Lean WsCore

def evName : WsEvent → String
  | .connect => "connect" | .disconnect => "disconnect" | .socketOpened => "socketOpened"
  | .helloAck => "helloAck" | .socketClosed => "socketClosed" | .retryTimerFired => "retryTimerFired"

def effName : WsEffect → String
  | .openSocket => "openSocket" | .sendHello => "sendHello" | .closeSocket => "closeSocket"
  | .scheduleRetry => "scheduleRetry" | .cancelRetry => "cancelRetry"

def asmName : Assumption → String
  | .noAckWhileDisconnected => "noAckWhileDisconnected" | .noSpuriousTimer => "noSpuriousTimer"

def stateJson (s : WsState) : Json :=
  Json.mkObj [("connected", toJson s.connected), ("ready", toJson s.ready),
    ("retryWaiting", toJson s.retryWaiting), ("retryCount", toJson s.retryCount)]

def strsJson (l : List String) : Json := Json.arr (l.map Json.str).toArray

def effsJson (l : List WsEffect) : Json := strsJson (l.map effName)

def violJson (s : WsState) (e : WsEvent) : Json := strsJson ((violatesAt s e).map asmName)

def stateOf (j : Json) : Except String WsState := do
  return ⟨← j.getObjValAs? Bool "connected", ← j.getObjValAs? Bool "ready",
    ← j.getObjValAs? Bool "retryWaiting", ← j.getObjValAs? Nat "retryCount"⟩

def eventOf (j : Json) : Except String WsEvent := do
  let n ← match j with
    | .str s => pure s
    | _ => j.getObjValAs? String "type"
  match allEvents.find? (evName · == n) with
  | some e => pure e
  | none => throw s!"unknown event: {n}"

structure Opts where
  model : String := "fixed"
  max : Nat := maxRetries

def parseOpts : List String → Opts → Opts
  | "--model" :: m :: rest, o => parseOpts rest { o with model := m }
  | "--max" :: n :: rest, o => parseOpts rest { o with max := n.toNat! }
  | _ :: rest, o => parseOpts rest o
  | [], o => o

def modelOf (o : Opts) : Except String Reducer :=
  if o.model == "fixed" then .ok (reduceWsM o.max)
  else if o.model == "v0" then .ok reduceWsV0
  else if o.model == "guarded" then .ok reduceWsGuarded
  else match mutants.find? (·.name == o.model) with
    | some m => .ok m.R
    | none => .error s!"unknown model: {o.model}"

partial def readAll (h : IO.FS.Stream) (acc : String) : IO String := do
  let line ← h.getLine
  if line.isEmpty then return acc else readAll h (acc ++ line)

def readJson : IO Json := do
  let input ← readAll (← IO.getStdin) ""
  IO.ofExcept (Json.parse input)

def stepJson (R : Reducer) (s : WsState) (e : WsEvent) : Json :=
  let st := R s e
  Json.mkObj [("event", Json.str (evName e)), ("state", stateJson st.state),
    ("effects", effsJson st.effects), ("violations", violJson s e)]

def cmdStep (R : Reducer) : IO Unit := do
  let arr ← IO.ofExcept (← readJson).getArr?
  let outs ← arr.mapM fun item => do
    let s ← IO.ofExcept (stateOf (← IO.ofExcept (item.getObjVal? "state")))
    let e ← IO.ofExcept (eventOf (← IO.ofExcept (item.getObjVal? "event")))
    pure (stepJson R s e)
  IO.println (Json.arr outs).compress

def cmdTrace (R : Reducer) : IO Unit := do
  let arr ← IO.ofExcept (← readJson).getArr?
  let outs ← arr.mapM fun tr => do
    let evs ← IO.ofExcept tr.getArr?
    let mut s := initWs
    let mut steps : Array Json := #[]
    for ej in evs do
      let e ← IO.ofExcept (eventOf ej)
      steps := steps.push (stepJson R s e)
      s := (R s e).state
    pure (Json.arr steps)
  IO.println (Json.arr outs).compress

/-- BFS，记录每个状态的最短事件路径 -/
partial def bfsPaths (R : Reducer) (legalOnly : Bool) :
    List (WsState × List WsEvent) → Array (WsState × List WsEvent) → Array (WsState × List WsEvent)
  | [], vis => vis
  | (q, p) :: qs, vis =>
    let (vis', newq) := allEvents.foldl (fun (acc : Array (WsState × List WsEvent) × List (WsState × List WsEvent)) e =>
      if legalOnly && !(violatesAt q e).isEmpty then acc else
      let t := (R q e).state
      if acc.1.any (·.1 == t) then acc else (acc.1.push (t, p ++ [e]), acc.2 ++ [(t, p ++ [e])]))
      (vis, [])
    bfsPaths R legalOnly (qs ++ newq) vis'

def idxOf (states : Array (WsState × List WsEvent)) (s : WsState) : Int :=
  match states.findIdx? (·.1 == s) with
  | some i => i
  | none => -1

def cmdExplore (o : Opts) (R : Reducer) : IO Unit := do
  let states := bfsPaths R false [(initWs, [])] #[(initWs, [])]
  let legalStates := bfsPaths R true [(initWs, [])] #[(initWs, [])]
  let sj := states.toList.zipIdx.map fun ((s, p), i) =>
    Json.mkObj [("id", toJson i), ("state", stateJson s), ("path", strsJson (p.map evName)),
      ("legallyReachable", toJson (legalStates.any (·.1 == s)))]
  let edges := states.toList.zipIdx.flatMap fun ((s, _), i) => allEvents.map fun e =>
    let st := R s e
    Json.mkObj [("from", toJson i), ("event", Json.str (evName e)), ("to", toJson (idxOf states st.state)),
      ("effects", effsJson st.effects), ("violations", violJson s e),
      ("legal", toJson (violatesAt s e).isEmpty)]
  let legalEdges := states.toList.foldl (fun n (s, _) =>
    n + (allEvents.filter fun e => (violatesAt s e).isEmpty).length) 0
  IO.println (Json.mkObj [("model", Json.str o.model), ("maxRetries", toJson o.max),
    ("stateCount", toJson states.size), ("legallyReachableCount", toJson legalStates.size),
    ("edgeCount", toJson edges.length), ("legalEdgeCount", toJson legalEdges),
    ("states", Json.arr sj.toArray), ("edges", Json.arr edges.toArray)]).compress

def cmdTable (o : Opts) (R : Reducer) : IO Unit := do
  let rows := (domainM o.max).flatMap fun s => allEvents.map fun e =>
    let st := R s e
    Json.mkObj [("from", stateJson s), ("event", Json.str (evName e)), ("state", stateJson st.state),
      ("effects", effsJson st.effects), ("violations", violJson s e), ("inv", toJson (invB s))]
  IO.println (Json.arr rows.toArray).compress

def cmdCheckLog (o : Opts) (R : Reducer) : IO Unit := do
  let arr ← IO.ofExcept (← readJson).getArr?
  let mut s := initWs
  let mut viol : Array Json := #[]
  let mut i := 0
  for ej in arr do
    let e ← IO.ofExcept (eventOf ej)
    let v := violatesAt s e
    if !v.isEmpty then
      viol := viol.push (Json.mkObj [("index", toJson i), ("event", Json.str (evName e)),
        ("stateBefore", stateJson s), ("violated", strsJson (v.map asmName))])
    s := (R s e).state
    i := i + 1
  IO.println (Json.mkObj [("model", Json.str o.model), ("events", toJson arr.size),
    ("ok", toJson viol.isEmpty), ("violations", Json.arr viol), ("finalState", stateJson s)]).compress

def b01 (b : Bool) : String := if b then "1" else "0"

def cmdGenTs (o : Opts) : IO Unit := do
  let R := reduceWsM o.max
  let dom := domainM o.max
  let rows := dom.flatMap fun s => allEvents.map fun e =>
    let st := R s e
    let effs := ", ".intercalate (st.effects.map fun f => s!"'{effName f}'")
    s!"  [{b01 s.connected}, {b01 s.ready}, {b01 s.retryWaiting}, {s.retryCount}, '{evName e}', " ++
    s!"{b01 st.state.connected}, {b01 st.state.ready}, {b01 st.state.retryWaiting}, {st.state.retryCount}, [{effs}]],"
  IO.println s!"// AUTO-GENERATED by `wscore gen-ts --max {o.max}` from WsCore.reduceWsM — DO NOT EDIT.
// {dom.length} states (retryCount from 0 to {o.max}) × 6 events = {rows.length} rows.
// Row layout [c, r, w, k, event, c', r', w', k', effects]
import type \{ EventType, WsEffect } from '../types.ts';

export const GEN_MAX_RETRIES = {o.max};
export const GEN_ROW_COUNT = {rows.length};

export type Bit = 0 | 1;
export type Row = readonly [Bit, Bit, Bit, number, EventType, Bit, Bit, Bit, number, readonly WsEffect[]];

export const TABLE: readonly Row[] = ["
  for r in rows do IO.println r
  IO.println "];"

def cmdMatrix : IO Unit := do
  let pj := props.map fun p =>
    Json.mkObj [("id", Json.str p.id), ("origin", Json.str p.origin), ("desc", Json.str p.desc)]
  let mj := mutants.map fun m =>
    let (dl, di) := diffProfile m.R
    Json.mkObj [("name", Json.str m.name), ("summary", Json.str m.summary), ("kind", Json.str m.kind),
      ("pass", Json.mkObj (props.map fun p => (p.id, toJson (p.check m.R)))),
      ("diffLegalEdges", toJson dl), ("diffIllegalEdges", toJson di)]
  let base := Json.mkObj (props.map fun p => (p.id, toJson (p.check reduceWs)))
  IO.println (Json.mkObj [("properties", Json.arr pj.toArray), ("reference", base),
    ("mutants", Json.arr mj.toArray)]).compress

def main (args : List String) : IO UInt32 := do
  let o := parseOpts (args.drop 1) {}
  try
    match args.head? with
    | some "step" => cmdStep (← IO.ofExcept (modelOf o))
    | some "trace" => cmdTrace (← IO.ofExcept (modelOf o))
    | some "explore" => cmdExplore o (← IO.ofExcept (modelOf o))
    | some "table" => cmdTable o (← IO.ofExcept (modelOf o))
    | some "checklog" => cmdCheckLog o (← IO.ofExcept (modelOf o))
    | some "gen-ts" => cmdGenTs o
    | some "matrix" => cmdMatrix
    | _ => IO.eprintln "usage: wscore (step|trace|explore|table|checklog|gen-ts|matrix) [--model M] [--max N]"; return 1
    return 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
