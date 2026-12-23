import Dns.Check

open Dns

def en (i : Nat) : String := String.singleton (Char.ofNat (65 + i))

def fmtPhase : Phase → String
  | .idle => "idle"
  | .applying v j => s!"apply v{v}@e{j}"
  | .cleaning v u => s!"clean(v{v}→v{u})"

def fmtRec : Option Nat → String
  | none => "empty"
  | some v => s!"v{v}"

def fmtSys (s : Sys) : String :=
  let recs := (s.dns.zipIdx.map fun (o, e) => s!"e{e}={fmtRec o}")
  let dels := ((List.range s.deleted.length).filter s.isDel).map (s!"v{·}")
  let ens := (s.ens.zipIdx.map fun (ph, i) => s!"{en i}:{fmtPhase ph}")
  let lease := match s.lease with | none => "" | some h => s!" lease={en h}"
  s!"latest=v{s.latest} marker=v{s.marker} records[{" ".intercalate recs}] deleted{dels} {" ".intercalate ens}{lease}"

def fmtAct : Act → String
  | .gen v => s!"Planner generates v{v}"
  | .pick i v => s!"{en i} picks v{v} after checking the marker"
  | .write i v e => s!"{en i} writes v{v} to e{e}"
  | .reject i _ e => s!"{en i} skips e{e} (equal or newer version)"
  | .abort i v => s!"{en i} aborts v{v}"
  | .finish i v => s!"{en i} finishes v{v}, marker := v{v}"
  | .delete i _ u => s!"{en i} deletes v{u} and matching records"
  | .keep i _ u => s!"{en i} skips v{u}"
  | .expire h => s!"{en h} lease expires"

def printCex (g : Graph) (c : Cex) : IO Unit := do
  IO.println s!"  0. initial → {fmtSys g.states[0]!}"
  let mut n := 1
  for (a, k) in c.path do
    IO.println s!"  {n}. {fmtAct a} → {fmtSys g.states[k]!}"
    n := n + 1

def mermaidOf (g : Graph) (p : Params) (c : Cex) : String := Id.run do
  let mut out := "sequenceDiagram\n  participant Planner\n"
  for i in [0:p.N] do
    out := out ++ s!"  participant {en i} as Enactor {en i}\n"
  out := out ++ "  participant DNS as DNS\n"
  for (a, k) in c.path do
    let s := g.states[k]!
    let recs := " ".intercalate (s.dns.zipIdx.map fun (o, e) => s!"e{e}={fmtRec o}")
    let line := match a with
      | .gen v => s!"  Planner->>Planner: generate v{v}\n"
      | .pick i v => s!"  {en i}->>DNS: read marker v{s.marker}, pick v{v}\n"
      | .write i v e => s!"  {en i}->>DNS: write e{e} := v{v}\n  Note over DNS: {recs}\n"
      | .reject i _ e => s!"  {en i}-->>DNS: skip e{e}\n"
      | .abort i v => s!"  {en i}-->>{en i}: abort v{v}\n"
      | .finish i v => s!"  {en i}->>DNS: marker := v{v}\n"
      | .delete i _ u => s!"  {en i}->>DNS: delete v{u} and matching records\n  Note over DNS: {recs}\n"
      | .keep i _ u => s!"  {en i}-->>DNS: skip v{u}\n"
      | .expire h => s!"  Note over {en h}: lease expires\n"
    out := out ++ line
  return out

def gridParams : List Params := [
  ⟨1, 2, 4, 1⟩, ⟨2, 2, 4, 1⟩, ⟨2, 2, 5, 1⟩, ⟨3, 2, 5, 1⟩, ⟨2, 3, 4, 1⟩, ⟨1, 3, 5, 1⟩,
  ⟨2, 3, 5, 1⟩, ⟨3, 3, 4, 1⟩, ⟨1, 2, 6, 2⟩, ⟨2, 3, 6, 2⟩
]

def fmtParams (p : Params) : String := s!"E={p.E} N={p.N} P={p.P} K={p.K}"

def mark (r : Option Cex) : String :=
  match r with
  | none => "✔"
  | some c => s!"✘{c.path.length}"

/-- 设计 × 参数 × 性质 的完整矩阵（markdown 表）。 -/
def cmdMatrix : IO Unit := do
  IO.println s!"| Design | Bounds | States | Edges | {" | ".intercalate (props.map (·.key))} | Concurrent write states |"
  IO.println s!"|{String.join (List.replicate (props.length + 5) "---|")}"
  for d in Design.all do
    for p in gridParams do
      let g := explore p d
      let ne := g.edges.foldl (· + ·.size) 0
      let cells := props.map fun pd => mark (checkProp p g pd)
      IO.println s!"| {d.name} | {fmtParams p} | {g.states.size} | {ne} | {" | ".intercalate cells} | {g.parallelWriteStates} |"

/-- 每个设计在所有参数上汇总：某性质只要在任一参数下有反例就算不成立，给出最短反例步数。 -/
def cmdSummary : IO Unit := do
  IO.println s!"| Design | {" | ".intercalate (props.map (·.key))} | Parallel |"
  IO.println s!"|---|{String.join (List.replicate (props.length + 1) "---|")}"
  for d in Design.all do
    let mut best : Array (Option Nat) := Array.replicate props.length none
    let mut par := 0
    for p in gridParams do
      let g := explore p d
      par := par + g.parallelWriteStates
      let mut idx := 0
      for pd in props do
        match checkProp p g pd with
        | some c =>
          let l := c.path.length
          best := best.set! idx (some (match best[idx]! with | some b => min b l | none => l))
        | none => pure ()
        idx := idx + 1
    let cells := best.toList.map fun o => match o with | none => "✔" | some l => s!"✘ {l}"
    IO.println s!"| {d.name} | {" | ".intercalate cells} | {if par > 0 then "yes" else "no"} |"

def parseNat! (s : String) : Nat := s.toNat!

def withCex (args : List String) (k : Design → Params → Graph → Cex → IO Unit) : IO UInt32 := do
  match args with
  | [ds, e, n, pp, kk, key] =>
    let some d := Design.ofString? ds | IO.eprintln s!"Unknown design {ds}"; return 2
    let p : Params := ⟨parseNat! e, parseNat! n, parseNat! pp, parseNat! kk⟩
    let some pd := props.find? (·.key == key) | IO.eprintln s!"Unknown property {key}"; return 2
    let g := explore p d
    match checkProp p g pd with
    | none => IO.println s!"{d.name} {fmtParams p} {pd.key} holds in {g.states.size} states"; return 0
    | some c => k d p g c; return 1
  | _ => IO.eprintln "Usage: <design> E N P K <property>"; return 2

/-- K 扫描：对每个 K，找出 base 设计出现「不可解析」所需的最小计划数，以及最短反例长度。 -/
def cmdKSweep : IO Unit := do
  IO.println "| K | Last safe P | First failing P | Shortest trace |"
  IO.println "|---|---|---|---|"
  for K in [0:5] do
    let mut safeP := 0
    let mut found : Option (Nat × Nat) := none
    for P in [1:K + 6] do
      if found.isNone then
        let p : Params := ⟨1, 2, P, K⟩
        let g := explore p .base
        match g.firstState resolvable with
        | some c => found := some (P, c.path.length)
        | none => safeP := P
    match found with
    | some (P, l) => IO.println s!"| {K} | {safeP} | {P} | {l} |"
    | none => IO.println s!"| {K} | ≥{safeP} | none | - |"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["matrix"] => cmdMatrix; return 0
  | ["summary"] => cmdSummary; return 0
  | ["ksweep"] => cmdKSweep; return 0
  | "trace" :: rest =>
    withCex rest fun d p g c => do
      IO.println s!"{d.name} {fmtParams p} {rest.getLast!} fails in {c.path.length} steps ({g.states.size} states)"
      printCex g c
  | "mermaid" :: rest =>
    withCex rest fun _ p g c => IO.print (mermaidOf g p c)
  | _ =>
    IO.eprintln "Usage: dnscheck matrix | summary | ksweep | trace <design> E N P K <property> | mermaid ..."
    return 2
