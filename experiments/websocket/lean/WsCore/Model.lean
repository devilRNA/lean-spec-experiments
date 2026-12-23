/-!
# Pure WebSocket connection manager

The disconnect rule follows Yokomoto's M3 Tech Blog example.
The five remaining transitions reconstruct its imperative TypeScript behavior.
See docs/websocket-experiment.en.md for the event contract.
-/
namespace WsCore

/-- 最多连续自动重连次数 -/
def maxRetries : Nat := 3

structure WsState where
  connected : Bool
  ready : Bool
  retryWaiting : Bool
  retryCount : Nat
  deriving DecidableEq, Repr, Inhabited

inductive WsEvent where
  | connect | disconnect | socketOpened | helloAck | socketClosed | retryTimerFired
  deriving DecidableEq, Repr, Inhabited

inductive WsEffect where
  | openSocket | sendHello | closeSocket | scheduleRetry | cancelRetry
  deriving DecidableEq, Repr, Inhabited

structure WsStep where
  state : WsState
  effects : List WsEffect
  deriving DecidableEq, Repr

abbrev Reducer := WsState → WsEvent → WsStep

def initWs : WsState := ⟨false, false, false, 0⟩

def allEvents : List WsEvent :=
  [.connect, .disconnect, .socketOpened, .helloAck, .socketClosed, .retryTimerFired]

theorem mem_allEvents (e : WsEvent) : e ∈ allEvents := by
  cases e <;> simp [allEvents]

/-- 修正版 Reducer，最大重试次数作为参数（用于“需求变更”实验）。 -/
def reduceWsM (max : Nat) (s : WsState) : WsEvent → WsStep
  | .connect =>
      if s.connected then ⟨s, []⟩
      else ⟨⟨true, false, false, 0⟩,
            (if s.retryWaiting then [.cancelRetry] else []) ++ [.openSocket]⟩
  | .disconnect =>
      ⟨⟨false, false, false, 0⟩,
        (if s.connected then [.closeSocket] else []) ++
        (if s.retryWaiting then [.cancelRetry] else [])⟩
  | .socketOpened => ⟨s, if s.connected then [.sendHello] else []⟩
  | .helloAck =>
      if s.connected then ⟨{ s with ready := true, retryCount := 0 }, []⟩ else ⟨s, []⟩
  | .socketClosed =>
      if s.connected then
        if s.retryCount ≥ max then
          ⟨{ s with connected := false, ready := false, retryWaiting := false }, []⟩
        else ⟨⟨false, false, true, s.retryCount + 1⟩, [.scheduleRetry]⟩
      else ⟨s, []⟩
  | .retryTimerFired =>
      -- 不加守卫：安全性依赖环境前提 noSpuriousTimer
      ⟨{ s with connected := true, ready := false, retryWaiting := false }, [.openSocket]⟩

/-- 修正后的正式模型 -/
def reduceWs : Reducer := reduceWsM maxRetries

/-- 只替换某一个事件的处理，用于构造 Bug 版与变异体 -/
def override (base : Reducer) (e0 : WsEvent) (f : WsState → WsStep) : Reducer :=
  fun s e => if e = e0 then f s else base s e

/-- 原文的设计 Bug：disconnect 忘记清 retryWaiting、也不取消计时器 -/
def reduceWsV0 : Reducer := override reduceWs .disconnect fun s =>
  ⟨{ s with connected := false, ready := false, retryCount := 0 },
    if s.connected then [.closeSocket] else []⟩

/-- 环境前提失效时的另一种修法：Reducer 拒绝过期计时器 -/
def reduceWsGuarded : Reducer := override reduceWs .retryTimerFired fun s =>
  if s.retryWaiting then reduceWs s .retryTimerFired else ⟨s, []⟩

def runFrom (R : Reducer) : WsState → List WsEvent → WsState
  | s, [] => s
  | s, e :: es => runFrom R (R s e).state es

/-- 一条事件序列产生的全部副作用 -/
def effectsFrom (R : Reducer) : WsState → List WsEvent → List WsEffect
  | _, [] => []
  | s, e :: es => (R s e).effects ++ effectsFrom R (R s e).state es

def runWs (evs : List WsEvent) : WsState := runFrom reduceWs initWs evs

end WsCore
