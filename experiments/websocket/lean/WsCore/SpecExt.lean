import WsCore.Explore
/-!
# 方案 C：补充的规格

The baseline leaves resource release and retry progress underspecified. This file adds three checks.
1. 副作用义务：状态复位必须伴随对应的资源释放（cancelRetry / closeSocket）。
2. 资源一致性：把 Wrapper 持有的 socket / 计时器建模出来，证明“状态 = 真实资源”；
   由此原文的两条环境前提从“假设”变成“定理”。
3. 业务进展：预算内必须重连、握手成功要清零计数、用户 connect 要开启新会话。
-/
namespace WsCore

/-! ## 工具：Inv 状态都在 16 个状态的有限集合里，单步性质可以 `decide` -/

theorem mem_invDomain_of_inv (s : WsState) (h : Inv s) : s ∈ invDomain :=
  List.mem_filter.2 ⟨(mem_domainM s maxRetries).2 h.retryCountLeMax, (invB_iff s).2 h⟩

/-! ## C1：disconnect 必须取消已预约的重连（文档建议的性质） -/

theorem disconnect_cancels_retry (s : WsState) (h : s.retryWaiting = true) :
    WsEffect.cancelRetry ∈ (reduceWs s .disconnect).effects := by
  simp [reduceWs, reduceWsM, h]

theorem disconnect_closes_socket (s : WsState) (h : s.connected = true) :
    WsEffect.closeSocket ∈ (reduceWs s .disconnect).effects := by
  simp [reduceWs, reduceWsM, h]

/-! ## C2：Wrapper 资源模型 -/

/-- Wrapper 实际持有的资源数 -/
structure Res where
  sockets : Nat
  timers : Nat
  deriving DecidableEq, Repr

/-- 状态所“声称”的资源 -/
def absRes (s : WsState) : Res :=
  ⟨if s.connected then 1 else 0, if s.retryWaiting then 1 else 0⟩

/-- Wrapper 忠实执行一条副作用 -/
def execEff (r : Res) : WsEffect → Res
  | .openSocket => { r with sockets := r.sockets + 1 }
  | .closeSocket => { r with sockets := r.sockets - 1 }
  | .scheduleRetry => { r with timers := r.timers + 1 }
  | .cancelRetry => { r with timers := r.timers - 1 }
  | .sendHello => r

/-- 物理上可能发生的事件：计时器存在才会触发；socket 存在才会有 open / ack / close -/
def envEnabled (r : Res) : WsEvent → Bool
  | .retryTimerFired => decide (r.timers > 0)
  | .socketOpened | .helloAck | .socketClosed => decide (r.sockets > 0)
  | .connect | .disconnect => true

/-- 环境事件本身消耗资源：计时器触发后消失，服务端断开后 socket 消失 -/
def envConsume (r : Res) : WsEvent → Res
  | .retryTimerFired => { r with timers := r.timers - 1 }
  | .socketClosed => { r with sockets := r.sockets - 1 }
  | _ => r

def resAfter (R : Reducer) (s : WsState) (r : Res) (e : WsEvent) : Res :=
  (R s e).effects.foldl execEff (envConsume r e)

/-- 单步资源一致性（Bool 版，供有限域检查） -/
def coherentB (R : Reducer) (s : WsState) (e : WsEvent) : Bool :=
  !envEnabled (absRes s) e || resAfter R s (absRes s) e == absRes (R s e).state

theorem coherent_all : ∀ s ∈ invDomain, ∀ e ∈ allEvents, coherentB reduceWs s e = true := by
  decide

/-- 资源一致性：执行完副作用后，真实资源与新状态完全对应 -/
theorem coherent_step (s : WsState) (hinv : Inv s) (e : WsEvent)
    (hen : envEnabled (absRes s) e = true) :
    resAfter reduceWs s (absRes s) e = absRes (reduceWs s e).state := by
  have := coherent_all s (mem_invDomain_of_inv s hinv) e (mem_allEvents e)
  simpa [coherentB, hen] using this

/-- 资源一致时，物理上可能发生的事件必然满足原文的两条环境前提 -/
theorem contract_of_enabled (s : WsState) (e : WsEvent)
    (hen : envEnabled (absRes s) e = true) : violatesAt s e = [] := by
  rcases s with ⟨c, r, w, k⟩
  cases e <;> cases c <;> cases w <;> simp_all [envEnabled, absRes, violatesAt]

/-- 组合系统（Reducer 状态 + Wrapper 资源）上“每一步事件物理上可能” -/
def SysOK (R : Reducer) : WsState → Res → List WsEvent → Prop
  | _, _, [] => True
  | s, r, e :: es => envEnabled r e = true ∧ SysOK R (R s e).state (resAfter R s r e) es

instance decSysOK (R : Reducer) : (s : WsState) → (r : Res) → (evs : List WsEvent) →
    Decidable (SysOK R s r evs)
  | _, _, [] => isTrue trivial
  | s, r, e :: es =>
    have := decSysOK R (R s e).state (resAfter R s r e) es
    inferInstanceAs (Decidable (_ ∧ _))

/-- **环境前提的消解**：只要 Wrapper 忠实执行副作用、环境只对存在的资源产生事件，
    原文假设的 noSpuriousTimer / noAckWhileDisconnected 对任何事件序列都自动成立。 -/
theorem contract_holds_physically (s : WsState) (hinv : Inv s) (evs : List WsEvent)
    (hok : SysOK reduceWs s (absRes s) evs) : ContractOK reduceWs s evs := by
  induction evs generalizing s with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨hen, hrest⟩ := hok
    refine ⟨contract_of_enabled s e hen, ?_⟩
    rw [coherent_step s hinv e hen] at hrest
    exact ih _ (inv_step s e hinv) hrest

/-- 推论：从初始状态出发，任意物理上可能的事件序列都满足原文的环境前提 -/
theorem contract_holds_from_init (evs : List WsEvent)
    (hok : SysOK reduceWs initWs (absRes initWs) evs) : ContractOK reduceWs initWs evs :=
  contract_holds_physically initWs inv_init evs hok

/-! ## C3：业务进展性质 -/

/-- 预算内断线必须预约重连（原文性质只限制“最多 3 次”，不要求“确实重连”） -/
theorem retry_when_budget_left (s : WsState) (hc : s.connected = true)
    (hk : s.retryCount < maxRetries) :
    (reduceWs s .socketClosed).state.retryWaiting = true ∧
    WsEffect.scheduleRetry ∈ (reduceWs s .socketClosed).effects := by
  rcases s with ⟨c, r, w, k⟩
  simp only at hc hk; subst hc
  have hk' : ¬ (k ≥ maxRetries) := by omega
  simp [reduceWs, reduceWsM, hk']

/-- 服务端一直不可用：首次连接 + 恰好 3 次自动重连，然后停止 -/
def serverDownTrace : List WsEvent :=
  [.connect] ++ (List.replicate maxRetries [.socketClosed, .retryTimerFired]).flatten ++ [.socketClosed]

theorem server_down_exact_retries :
    (effectsFrom reduceWs initWs serverDownTrace).count .openSocket = 1 + maxRetries ∧
    runWs serverDownTrace = ⟨false, false, false, maxRetries⟩ := by
  decide

/-- 握手成功后“连续重试次数”清零 -/
theorem ack_resets_count (s : WsState) (hc : s.connected = true) :
    (reduceWs s .helloAck).state.ready = true ∧ (reduceWs s .helloAck).state.retryCount = 0 := by
  simp [reduceWs, reduceWsM, hc]

/-- 用户主动 connect 开启新会话：重试预算回满、旧计时器取消 -/
theorem connect_fresh (s : WsState) (hc : s.connected = false) :
    (reduceWs s .connect).state = ⟨true, false, false, 0⟩ ∧
    WsEffect.openSocket ∈ (reduceWs s .connect).effects ∧
    (s.retryWaiting = true → WsEffect.cancelRetry ∈ (reduceWs s .connect).effects) := by
  rcases s with ⟨c, r, w, k⟩
  simp only at hc; subst hc
  cases w <;> simp [reduceWs, reduceWsM]

/-! ## 文档 C 的第一个实验：保留状态复位、删掉 cancelRetry -/

def reduceWsNoCancel : Reducer := override reduceWs .disconnect fun s =>
  ⟨⟨false, false, false, 0⟩, if s.connected then [.closeSocket] else []⟩

/-- 原文的状态后置条件对这个错误版本**仍然成立**（可证明） -/
theorem noCancel_still_satisfies_disconnect_stops_all (s : WsState) :
    (reduceWsNoCancel s .disconnect).state.connected = false ∧
    (reduceWsNoCancel s .disconnect).state.ready = false ∧
    (reduceWsNoCancel s .disconnect).state.retryWaiting = false ∧
    (reduceWsNoCancel s .disconnect).state.retryCount = 0 := by
  simp [reduceWsNoCancel, override]

/-- 在原文的环境前提下，它甚至满足轨迹级的“断开后不再重连” -/
theorem noCancel_stays_off_under_contract (s : WsState) (evs : List WsEvent)
    (hnc : WsEvent.connect ∉ evs)
    (hok : ContractOK reduceWsNoCancel (reduceWsNoCancel s .disconnect).state evs) :
    (runFrom reduceWsNoCancel (reduceWsNoCancel s .disconnect).state evs).connected = false := by
  refine (stays_off_of_step reduceWsNoCancel _ ?_ _ evs ?_ hnc hok).1
  · intro ⟨c, r, w, k⟩ e ⟨hc, hw⟩ hne hv
    simp only at hc hw; subst hc hw
    cases e <;> simp_all [Off, reduceWsNoCancel, override, reduceWs, reduceWsM, violatesAt]
  · simp [Off, reduceWsNoCancel, override]

/-- 但补充的副作用义务能把它区分出来 -/
theorem noCancel_violates_cancel_obligation :
    ¬ ∀ s : WsState, s.retryWaiting = true →
      WsEffect.cancelRetry ∈ (reduceWsNoCancel s .disconnect).effects := by
  intro h
  have := h ⟨false, false, true, 1⟩ rfl
  simp [reduceWsNoCancel, override] at this

/-- 资源模型下它的真实后果：计时器残留，disconnect 后仍会重连 -/
theorem noCancel_reconnects_physically :
    let s := runFrom reduceWsNoCancel initWs [.connect, .socketClosed]
    let r := ⟨0, 1⟩
    SysOK reduceWsNoCancel s r [.disconnect, .retryTimerFired] ∧
    (runFrom reduceWsNoCancel s [.disconnect, .retryTimerFired]).connected = true := by
  decide

end WsCore
