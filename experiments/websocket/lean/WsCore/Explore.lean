import WsCore.Env
/-!
# 方案 B：可达状态穷举与“穷举测试完备性”的证明

思路：Reducer 是纯函数，所以只要可达状态集合 `reach` 对全部事件封闭，
“任意事件序列”就只会经过 `reach × allEvents` 中的边。
因此测完这些边 = 覆盖了模型的全部可能行为（在 TS 也是同一状态的纯函数这一前提下）。
-/
namespace WsCore

def succs (R : Reducer) (s : WsState) : List WsState :=
  allEvents.map fun e => (R s e).state

/-- 带燃料的 BFS（燃料只为保证可终止，实际 10 轮左右就结束） -/
def bfsAux (R : Reducer) : Nat → List WsState → List WsState → List WsState
  | 0, _, vis => vis
  | _, [], vis => vis
  | n + 1, q :: qs, vis =>
    let new := ((succs R q).filter fun t => !vis.contains t).eraseDups
    bfsAux R n (qs ++ new) (vis ++ new)

def reachable (R : Reducer) : List WsState := bfsAux R 200 [initWs] [initWs]

def reach : List WsState := reachable reduceWs

/-- 可达状态数 = 2·maxRetries + 4（maxRetries=3 时为 10） -/
theorem reach_length : reach.length = 2 * maxRetries + 4 := by decide

theorem init_mem_reach : initWs ∈ reach := by decide

/-- 可达集合对全部事件封闭 -/
theorem reach_closed : ∀ s ∈ reach, ∀ e ∈ allEvents, (reduceWs s e).state ∈ reach := by
  decide

/-- 任意事件序列到达的状态都在 `reach` 中 -/
theorem runFrom_mem_reach (s : WsState) (hs : s ∈ reach) (evs : List WsEvent) :
    runFrom reduceWs s evs ∈ reach := by
  induction evs generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih _ (reach_closed s hs e (mem_allEvents e))

theorem all_traces_in_reach (evs : List WsEvent) : runWs evs ∈ reach :=
  runFrom_mem_reach initWs init_mem_reach evs

/-- 穷举测试的完备性：若实现 `impl` 在全部可达边上与模型一致，
    则对任意事件序列，两者逐步产生相同的状态与副作用。 -/
theorem edge_agreement_implies_trace_agreement (impl : Reducer)
    (hedge : ∀ s ∈ reach, ∀ e ∈ allEvents, impl s e = reduceWs s e)
    (s : WsState) (hs : s ∈ reach) (evs : List WsEvent) :
    runFrom impl s evs = runFrom reduceWs s evs ∧
    effectsFrom impl s evs = effectsFrom reduceWs s evs := by
  induction evs generalizing s with
  | nil => simp [runFrom, effectsFrom]
  | cons e es ih =>
    have he := hedge s hs e (mem_allEvents e)
    have hs' := reach_closed s hs e (mem_allEvents e)
    obtain ⟨ih1, ih2⟩ := ih _ hs'
    simp only [runFrom, effectsFrom, he]
    exact ⟨ih1, by rw [ih2]⟩

/-! ## 有限定义域（生成转换表用） -/

/-- 状态定义域：3 个布尔量 × retryCount ∈ {0..max}，共 8(max+1) 个状态 -/
def domainM (max : Nat) : List WsState :=
  [false, true].flatMap fun c => [false, true].flatMap fun r =>
    [false, true].flatMap fun w => (List.range (max + 1)).map fun k => ⟨c, r, w, k⟩

def domain : List WsState := domainM maxRetries

theorem domain_length : domain.length = 8 * (maxRetries + 1) := by decide

theorem mem_domainM (s : WsState) (max : Nat) : s ∈ domainM max ↔ s.retryCount ≤ max := by
  rcases s with ⟨c, r, w, k⟩
  cases c <;> cases r <;> cases w <;> simp [domainM] <;> omega

theorem domain_closed : ∀ s ∈ domain, ∀ e ∈ allEvents, (reduceWs s e).state ∈ domain := by
  decide

theorem reach_sub_domain : ∀ s ∈ reach, s ∈ domain := by decide

def invB (s : WsState) : Bool :=
  (!s.ready || s.connected) && (!s.connected || !s.retryWaiting) && decide (s.retryCount ≤ maxRetries)

theorem invB_iff (s : WsState) : invB s = true ↔ Inv s := by
  rcases s with ⟨c, r, w, k⟩
  constructor
  · intro h; cases c <;> cases r <;> cases w <;> simp_all [invB] <;> exact ⟨by simp, by simp, h⟩
  · intro ⟨h1, h2, h3⟩; cases c <;> cases r <;> cases w <;> simp_all [invB]

/-- 满足不变量的 16 个状态 -/
def invDomain : List WsState := domain.filter invB

theorem invDomain_length : invDomain.length = 4 * (maxRetries + 1) := by decide

end WsCore
