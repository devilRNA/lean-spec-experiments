import WsCore.SpecExt
/-!
# 方案 C：模型级变异体 × 性质矩阵

每条性质写成 `Reducer → Bool` 的有限检查（16 个 Inv 状态 / 有界轨迹）。
有限检查失败 = 找到真实反例；通过只说明“这条性质区分不了这个变异体”。
-/
namespace WsCore

def giveUp (s : WsState) : WsStep :=
  ⟨{ s with connected := false, ready := false, retryWaiting := false }, []⟩

def retryStep (s : WsState) : WsStep := ⟨⟨false, false, true, s.retryCount + 1⟩, [.scheduleRetry]⟩

structure Mutant where
  name : String
  summary : String
  /-- bug：违反业务意图；equivalent?：可能与规格等价；benign：另一种合法实现 -/
  kind : String
  R : Reducer

def mutants : List Mutant := [
  ⟨"m01_disconnect_keeps_retry", "Disconnect leaves the retry timer running and the flag set", "bug",
    reduceWsV0⟩,
  ⟨"m02_disconnect_no_cancel", "Disconnect resets the flags but omits cancelRetry", "bug",
    reduceWsNoCancel⟩,
  ⟨"m03_retry_boundary_gt", "Change >= to > and allow one extra retry", "bug",
    override reduceWs .socketClosed fun s =>
      if s.connected then (if s.retryCount > maxRetries then giveUp s else retryStep s) else ⟨s, []⟩⟩,
  ⟨"m04_retry_boundary_early", "Stop one retry early", "bug",
    reduceWsM (maxRetries - 1)⟩,
  ⟨"m05_never_retry", "Never retry after a close", "bug",
    override reduceWs .socketClosed fun s => if s.connected then giveUp s else ⟨s, []⟩⟩,
  ⟨"m06_connect_no_cancel", "Keep the pending timer on a fresh connect", "bug",
    override reduceWs .connect fun s =>
      if s.connected then ⟨s, []⟩ else ⟨⟨true, false, false, 0⟩, [.openSocket]⟩⟩,
  ⟨"m07_ack_no_reset_count", "Keep the retry count on helloAck", "bug",
    override reduceWs .helloAck fun s =>
      if s.connected then ⟨{ s with ready := true }, []⟩ else ⟨s, []⟩⟩,
  ⟨"m08_disconnect_no_close", "Omit closeSocket on disconnect", "bug",
    override reduceWs .disconnect fun s =>
      ⟨⟨false, false, false, 0⟩, if s.retryWaiting then [.cancelRetry] else []⟩⟩,
  ⟨"m09_connect_keeps_count", "Keep the retry count on a fresh connect", "bug",
    override reduceWs .connect fun s =>
      if s.connected then ⟨s, []⟩
      else ⟨⟨true, false, false, s.retryCount⟩,
            (if s.retryWaiting then [.cancelRetry] else []) ++ [.openSocket]⟩⟩,
  ⟨"m10_hello_when_disconnected", "Send hello even when disconnected", "bug",
    override reduceWs .socketOpened fun s => ⟨s, [.sendHello]⟩⟩,
  ⟨"m11_disconnect_effect_order", "Swap the order of disconnect effects", "equivalent?",
    override reduceWs .disconnect fun s =>
      ⟨⟨false, false, false, 0⟩,
        (if s.retryWaiting then [.cancelRetry] else []) ++ (if s.connected then [.closeSocket] else [])⟩⟩,
  ⟨"m12_timer_guarded", "Ignore stale timers", "benign",
    reduceWsGuarded⟩
]

/-! ## 有界轨迹检查 -/

/-- 按原文环境前提剪枝：disconnect 之后（其后无 connect）不得再 openSocket / 重新 connected -/
def contractOffOK (R : Reducer) : Nat → WsState → Bool → Bool
  | 0, _, _ => true
  | d + 1, s, after => allEvents.all fun e =>
      if !(violatesAt s e).isEmpty then true else
      let st := R s e
      let after' := if e = .disconnect then true else if e = .connect then false else after
      let bad := after' && (st.effects.contains .openSocket || st.state.connected)
      !bad && contractOffOK R d st.state after'

/-- 按资源模型剪枝（计时器存在才会触发 ...），检查同一业务意图 -/
def physOffOK (R : Reducer) : Nat → WsState → Res → Bool → Bool
  | 0, _, _, _ => true
  | d + 1, s, r, after => allEvents.all fun e =>
      if !envEnabled r e then true else
      let st := R s e
      let after' := if e = .disconnect then true else if e = .connect then false else after
      let bad := after' && (st.effects.contains .openSocket || st.state.connected)
      !bad && physOffOK R d st.state (resAfter R s r e) after'

/-- 服务端一直不可用：socket 一开就断、计时器到点就触发，直到不再有事件 -/
def serverDownRun (R : Reducer) : Nat → WsState → Nat → WsState × Nat
  | 0, s, n => (s, n)
  | f + 1, s, n =>
    if s.connected then
      let st := R s .socketClosed
      serverDownRun R f st.state (n + st.effects.count .openSocket)
    else if s.retryWaiting then
      let st := R s .retryTimerFired
      serverDownRun R f st.state (n + st.effects.count .openSocket)
    else (s, n)

def serverDownB (R : Reducer) : Bool :=
  let st := R initWs .connect
  let (s, n) := serverDownRun R 30 st.state (st.effects.count .openSocket)
  n == 1 + maxRetries && !s.connected && !s.retryWaiting

/-! ## 性质列表 -/

structure PropCheck where
  id : String
  origin : String   -- "article" / "added"
  desc : String
  check : Reducer → Bool

def forallInv (p : WsState → Bool) : Bool := invDomain.all p

def props : List PropCheck := [
  ⟨"A1_inv_preserved", "article", "Every step preserves Inv",
    fun R => forallInv fun s => allEvents.all fun e => invB (R s e).state⟩,
  ⟨"A2_disconnect_stops_all", "article", "Disconnect resets all state fields",
    fun R => forallInv fun s => (R s .disconnect).state == initWs⟩,
  ⟨"A3_sendHello_only_connected", "article", "Only a connected client can send hello",
    fun R => forallInv fun s => allEvents.all fun e =>
      !(R s e).effects.contains .sendHello || s.connected⟩,
  ⟨"A4_retry_safe_under_contract", "article", "Under the contract a timer only opens a socket and starts disconnected",
    fun R => forallInv fun s => !(violatesAt s .retryTimerFired).isEmpty ||
      (!s.connected && (R s .retryTimerFired).effects == [.openSocket])⟩,
  ⟨"N0_stays_off_under_contract", "added", "Stay disconnected under the environment contract",
    fun R => contractOffOK R 6 initWs false⟩,
  ⟨"N1_disconnect_cancels_retry", "added", "Cancel pending retries on disconnect",
    fun R => forallInv fun s => !s.retryWaiting || (R s .disconnect).effects.contains .cancelRetry⟩,
  ⟨"N1b_disconnect_closes_socket", "added", "Close an existing socket on disconnect",
    fun R => forallInv fun s => !s.connected || (R s .disconnect).effects.contains .closeSocket⟩,
  ⟨"N2_resource_coherent", "added", "Match live sockets and timers to the new state",
    fun R => forallInv fun s => allEvents.all fun e => coherentB R s e⟩,
  ⟨"N3_stays_off_physical", "added", "Stay disconnected under the resource model",
    fun R => physOffOK R 6 initWs (absRes initWs) false⟩,
  ⟨"N4_retry_when_budget_left", "added", "Schedule a retry while budget remains",
    fun R => forallInv fun s => !(s.connected && decide (s.retryCount < maxRetries)) ||
      ((R s .socketClosed).state.retryWaiting && (R s .socketClosed).effects.contains .scheduleRetry)⟩,
  ⟨"N5_server_down_exact", "added", "With a server that always fails, stop after the first attempt and three retries",
    serverDownB⟩,
  ⟨"N6_ack_resets_count", "added", "An acknowledgement resets the counter and sets ready",
    fun R => forallInv fun s => !s.connected ||
      ((R s .helloAck).state.ready && (R s .helloAck).state.retryCount == 0)⟩,
  ⟨"N7_connect_fresh", "added", "Opening a fresh connection resets the counter",
    fun R => forallInv fun s => s.connected ||
      ((R s .connect).state == ⟨true, false, false, 0⟩ && (R s .connect).effects.contains .openSocket)⟩
]

/-- 正确模型通过全部性质（编译期检查） -/
theorem reduceWs_passes_all : props.all (fun p => p.check reduceWs) = true := by
  native_decide

/-- 与正确模型在可达边上的差异：(合法边差异数, 违反前提边差异数) -/
def diffProfile (R : Reducer) : Nat × Nat :=
  reach.foldl (fun acc s => allEvents.foldl (fun acc e =>
    if R s e == reduceWs s e then acc
    else if (violatesAt s e).isEmpty then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1)) acc) (0, 0)

end WsCore
