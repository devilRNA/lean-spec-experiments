import WsCore.Spec
/-!
# 环境前提（阶段③）

`violatesAt` 与原文一致：只列出两条前提。
-/
namespace WsCore

inductive Assumption where
  | noAckWhileDisconnected
  | noSpuriousTimer
  deriving DecidableEq, Repr

def violatesAt (s : WsState) : WsEvent → List Assumption
  | .helloAck => if s.connected then [] else [.noAckWhileDisconnected]
  | .retryTimerFired => if s.retryWaiting then [] else [.noSpuriousTimer]
  | _ => []

/-- 原文 `retry_safe_under_contract` -/
theorem retry_safe_under_contract {s : WsState} (hinv : Inv s)
    (h : violatesAt s .retryTimerFired = []) :
    s.connected = false ∧ (reduceWs s .retryTimerFired).effects = [.openSocket] := by
  obtain ⟨_, h2, _⟩ := hinv
  rcases s with ⟨c, r, w, k⟩
  simp only [violatesAt] at h
  cases w <;> cases c <;> simp_all [reduceWs, reduceWsM]

/-- 每一步都满足谓词 `P` 的事件序列 -/
def StepsOK (R : Reducer) (P : WsState → WsEvent → Prop) : WsState → List WsEvent → Prop
  | _, [] => True
  | s, e :: es => P s e ∧ StepsOK R P (R s e).state es

instance decStepsOK (R : Reducer) (P : WsState → WsEvent → Prop) [∀ s e, Decidable (P s e)] :
    (s : WsState) → (evs : List WsEvent) → Decidable (StepsOK R P s evs)
  | _, [] => isTrue trivial
  | s, e :: es =>
    have := decStepsOK R P (R s e).state es
    inferInstanceAs (Decidable (_ ∧ _))

/-- 一条事件序列的每一步都满足原文的环境前提 -/
abbrev ContractOK (R : Reducer) : WsState → List WsEvent → Prop :=
  StepsOK R (fun s e => violatesAt s e = [])

/-- “停止状态”：没有 socket，也没有预约中的重连 -/
def Off (s : WsState) : Prop := s.connected = false ∧ s.retryWaiting = false

/-- 通用引理：若从停止状态出发、每一步（除 connect 外、在允许的事件下）都保持停止且不发 openSocket，
    则整条序列都如此。 -/
theorem stays_off_of_step (R : Reducer) (P : WsState → WsEvent → Prop)
    (hstep : ∀ s e, Off s → e ≠ .connect → P s e →
      Off (R s e).state ∧ WsEffect.openSocket ∉ (R s e).effects) :
    ∀ (s : WsState) (evs : List WsEvent), Off s → WsEvent.connect ∉ evs → StepsOK R P s evs →
      (runFrom R s evs).connected = false ∧ WsEffect.openSocket ∉ effectsFrom R s evs := by
  intro s evs hs hnc hok
  induction evs generalizing s with
  | nil => simp [runFrom, effectsFrom, hs.1]
  | cons e es ih =>
    simp only [List.mem_cons, not_or] at hnc
    obtain ⟨hne, hnc'⟩ := hnc
    obtain ⟨hp, hok'⟩ := hok
    obtain ⟨hoff, hno⟩ := hstep s e hs (Ne.symm hne) hp
    obtain ⟨ih1, ih2⟩ := ih _ hoff hnc' hok'
    exact ⟨by simpa [runFrom] using ih1, by simp [effectsFrom, hno, ih2]⟩

/-- 业务意图（轨迹级，新增）：停止后只要用户不再 connect，在环境前提成立的任何事件序列下都不会重连。 -/
theorem stays_off (s : WsState) (hs : Off s) (evs : List WsEvent)
    (hnc : WsEvent.connect ∉ evs) (hok : ContractOK reduceWs s evs) :
    (runFrom reduceWs s evs).connected = false ∧
    WsEffect.openSocket ∉ effectsFrom reduceWs s evs := by
  refine stays_off_of_step reduceWs _ ?_ s evs hs hnc hok
  intro ⟨c, r, w, k⟩ e ⟨hc, hw⟩ hne hv
  simp only at hc hw; subst hc hw
  cases e <;> simp_all [Off, reduceWs, reduceWsM, violatesAt]

theorem off_after_disconnect (s : WsState) : Off (reduceWs s .disconnect).state := by
  simp [Off, reduceWs, reduceWsM]

/-- 用户 disconnect 之后不会自行重连（在环境前提成立时） -/
theorem disconnect_stays_off (s : WsState) (evs : List WsEvent)
    (hnc : WsEvent.connect ∉ evs) (hok : ContractOK reduceWs (reduceWs s .disconnect).state evs) :
    (runFrom reduceWs (reduceWs s .disconnect).state evs).connected = false ∧
    WsEffect.openSocket ∉ effectsFrom reduceWs (reduceWs s .disconnect).state evs :=
  stays_off _ (off_after_disconnect s) evs hnc hok

/-- 加守卫的版本：不需要任何环境前提 -/
theorem guarded_disconnect_stays_off (s : WsState) (evs : List WsEvent)
    (hnc : WsEvent.connect ∉ evs) :
    (runFrom reduceWsGuarded (reduceWsGuarded s .disconnect).state evs).connected = false ∧
    WsEffect.openSocket ∉
      effectsFrom reduceWsGuarded (reduceWsGuarded s .disconnect).state evs := by
  have hall : ∀ t evs, StepsOK reduceWsGuarded (fun _ _ => True) t evs := by
    intro t evs
    induction evs generalizing t with
    | nil => trivial
    | cons e es ih => exact ⟨trivial, ih _⟩
  refine stays_off_of_step reduceWsGuarded (fun _ _ => True) ?_ _ evs ?_ hnc (hall _ _)
  · intro ⟨c, r, w, k⟩ e ⟨hc, hw⟩ hne _
    simp only at hc hw; subst hc hw
    cases e <;> simp_all [Off, reduceWsGuarded, override, reduceWs, reduceWsM]
  · simp [Off, reduceWsGuarded, override, reduceWs, reduceWsM]

/-- 原文的设计 Bug 在轨迹层面的后果：即使环境前提全部成立，disconnect 之后仍会重连。
    （机器检查的反例） -/
theorem v0_reconnects_after_disconnect :
    let s := runFrom reduceWsV0 initWs [.connect, .socketClosed]
    let s' := (reduceWsV0 s .disconnect).state
    ContractOK reduceWsV0 s' [.retryTimerFired] ∧
    (runFrom reduceWsV0 s' [.retryTimerFired]).connected = true := by
  decide

end WsCore
