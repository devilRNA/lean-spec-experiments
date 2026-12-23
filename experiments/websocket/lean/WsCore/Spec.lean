import WsCore.Model
/-!
# 原文的不变量与后置条件（阶段①）
-/
namespace WsCore

structure Inv (s : WsState) : Prop where
  readyImpliesConnected : s.ready = true → s.connected = true
  noRetryWhileConnected : s.connected = true → s.retryWaiting = false
  retryCountLeMax : s.retryCount ≤ maxRetries

theorem inv_init : Inv initWs :=
  ⟨by simp [initWs], by simp [initWs], by simp [initWs, maxRetries]⟩

theorem inv_step (s : WsState) (e : WsEvent) (h : Inv s) : Inv (reduceWs s e).state := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases s with ⟨c, r, w, k⟩
  cases e <;> simp only [reduceWs, reduceWsM] <;> constructor <;> grind [maxRetries]

theorem inv_runFrom (s : WsState) (evs : List WsEvent) (h : Inv s) :
    Inv (runFrom reduceWs s evs) := by
  induction evs generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (inv_step s e h)

/-- 原文 `inv_run`：任意事件序列之后不变量都成立 -/
theorem inv_run (evs : List WsEvent) : Inv (runWs evs) :=
  inv_runFrom initWs evs inv_init

/-- 原文 `disconnect_stops_all`：disconnect 之后四个状态变量全部复位 -/
theorem disconnect_stops_all (s : WsState) :
    (reduceWs s .disconnect).state.connected = false ∧
    (reduceWs s .disconnect).state.ready = false ∧
    (reduceWs s .disconnect).state.retryWaiting = false ∧
    (reduceWs s .disconnect).state.retryCount = 0 := by
  simp [reduceWs, reduceWsM]

/-- 原文 `sendHello_only_connected` -/
theorem sendHello_only_connected (s : WsState) (e : WsEvent)
    (h : WsEffect.sendHello ∈ (reduceWs s e).effects) : s.connected = true := by
  cases e <;> simp only [reduceWs, reduceWsM] at h <;> grind

end WsCore
