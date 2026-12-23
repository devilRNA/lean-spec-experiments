import Std.Data.HashMap
import Dns.Model

/-!
# 穷举可达性分析

BFS 遍历全部可达状态，记录前驱以便还原最短反例；
进展性质用反向可达性计算（有限图上的「总能到达」）。
-/
namespace Dns
open Std

structure Graph where
  states : Array Sys
  parent : Array (Option (Nat × Act))
  depth  : Array Nat
  edges  : Array (Array (Nat × Act))

def explore (p : Params) (d : Design) : Graph := Id.run do
  let s0 := init p
  let mut idx : HashMap Sys Nat := (∅ : HashMap Sys Nat).insert s0 0
  let mut states : Array Sys := #[s0]
  let mut parent : Array (Option (Nat × Act)) := #[none]
  let mut depth : Array Nat := #[0]
  let mut edges : Array (Array (Nat × Act)) := #[]
  let mut k := 0
  while k < states.size do
    let s := states[k]!
    let dk := depth[k]!
    let mut out : Array (Nat × Act) := #[]
    for (a, t) in succs p d s do
      match idx.get? t with
      | some j => out := out.push (j, a)
      | none =>
        let j := states.size
        idx := idx.insert t j
        states := states.push t
        parent := parent.push (some (k, a))
        depth := depth.push (dk + 1)
        out := out.push (j, a)
    edges := edges.push out
    k := k + 1
  return { states, parent, depth, edges }

/-- 从初始状态到 k 的路径（BFS 树上的最短路径）。 -/
def Graph.pathTo (g : Graph) (k : Nat) : List (Act × Nat) := Id.run do
  let mut acc : List (Act × Nat) := []
  let mut cur := k
  for _ in [0:g.states.size] do
    match g.parent[cur]! with
    | none => break
    | some (q, a) =>
      acc := (a, cur) :: acc
      cur := q
  return acc

/-- 反例：到达违规状态的路径；边性质时最后一步就是违规的那一步。 -/
structure Cex where
  path : List (Act × Nat)
deriving Inhabited

def Graph.firstState (g : Graph) (ok : Sys → Bool) : Option Cex := Id.run do
  for k in [0:g.states.size] do
    if !ok g.states[k]! then return some ⟨g.pathTo k⟩
  return none

def Graph.firstEdge (g : Graph) (ok : Sys → Act → Sys → Bool) : Option Cex := Id.run do
  let mut best : Option (Nat × Nat × Act) := none  -- (深度, 源, 动作, 目标) 取最短
  let mut bestT := 0
  for k in [0:g.states.size] do
    for (j, a) in g.edges[k]! do
      if !ok g.states[k]! a g.states[j]! then
        match best with
        | some (dep, _, _) => if g.depth[k]! < dep then best := some (g.depth[k]!, k, a); bestT := j
        | none => best := some (g.depth[k]!, k, a); bestT := j
  match best with
  | none => return none
  | some (_, k, a) => return some ⟨g.pathTo k ++ [(a, bestT)]⟩

/-- 进展性：只用 `allowed` 的边，能否从每个可达状态到达 `goal`。返回第一个（最浅的）到不了的状态。 -/
def Graph.firstStuckFrom (g : Graph) (start : Sys → Bool) (goal : Sys → Bool) (allowed : Act → Bool) :
    Option Cex := Id.run do
  let n := g.states.size
  let mut rev : Array (Array Nat) := Array.replicate n #[]
  for k in [0:n] do
    for (j, a) in g.edges[k]! do
      if allowed a then rev := rev.modify j (·.push k)
  let mut good : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  for k in [0:n] do
    if goal g.states[k]! then
      good := good.set! k true
      stack := stack.push k
  while h : stack.size > 0 do
    let j := stack[stack.size - 1]
    stack := stack.pop
    for k in rev[j]! do
      if !good[k]! then
        good := good.set! k true
        stack := stack.push k
  for k in [0:n] do
    if !good[k]! && start g.states[k]! then return some ⟨g.pathTo k⟩
  return none

def Graph.firstStuck (g : Graph) (goal : Sys → Bool) (allowed : Act → Bool) : Option Cex :=
  g.firstStuckFrom (fun _ => true) goal allowed

/-- 存在两个不同 Enactor 下一步都能成功写入的可达状态数（衡量是否仍允许并行更新）。 -/
def Graph.parallelWriteStates (g : Graph) : Nat := Id.run do
  let mut c := 0
  for k in [0:g.states.size] do
    let ws := (g.edges[k]!.toList.filterMap fun (_, a) => if a.isWrite then a.actor else none).eraseDups
    if ws.length ≥ 2 then c := c + 1
  return c

/-! ## 性质清单 -/

inductive PropKind where
  | state (f : Sys → Bool)
  | edge (f : Sys → Act → Sys → Bool)
  | heal (goal : Sys → Bool) (allowed : Params → Act → Bool)
  | healFrom (start goal : Sys → Bool)  -- 从满足 start 的状态出发，不等新计划能否收敛
  | healFromAll (start goal : Sys → Bool)  -- 同上，但允许 Planner 继续出新计划
  | healEach (goal : Sys → Bool)  -- 任意一个 Enactor 永久停滞时，其余实例仍能收敛

structure PropDef where
  key   : String
  name  : String
  group : String  -- "初始" / "意图" / "内部"
  kind  : Params → PropKind

def props : List PropDef := [
  ⟨"pickNewer", "只应用比已应用更新的计划", "初始", fun _ => .edge fun s a _ => pickNewer s a⟩,
  ⟨"deleteStale", "只清理显著陈旧的计划", "初始", fun p => .edge fun _ a _ => deleteStale p a⟩,
  ⟨"latestAlive", "最新计划不被清理", "初始", fun _ => .state latestAlive⟩,
  ⟨"resolvable", "每个 endpoint 始终可解析", "意图", fun _ => .state resolvable⟩,
  ⟨"noDangling", "记录不指向已清理的计划", "意图", fun _ => .state noDangling⟩,
  ⟨"monotone", "endpoint 版本不倒退", "意图", fun _ => .edge fun s _ t => monoEdge s t⟩,
  ⟨"heal", "不等新计划也能收敛到最新", "意图", fun _ => .heal converged fun _ a => !a.isGen⟩,
  ⟨"healStall", "一个实例停滞，其余仍能收敛", "意图", fun _ => .healEach converged⟩,
  ⟨"emptyHeal", "出现空记录后不等新计划能恢复", "意图", fun _ => .healFrom (fun s => !resolvable s) converged⟩,
  ⟨"emptyHealNew", "出现空记录后来了新计划能恢复", "意图",
    fun p => .healFromAll (fun s => !resolvable s && s.latest < p.P) converged⟩,
  ⟨"markerMono", "已应用标记不倒退", "内部", fun _ => .edge fun s _ t => markerMono s t⟩
]

def checkProp (p : Params) (g : Graph) (pd : PropDef) : Option Cex :=
  match pd.kind p with
  | .state f => g.firstState f
  | .edge f => g.firstEdge f
  | .heal goal allowed => g.firstStuck goal (allowed p)
  | .healFrom start goal => g.firstStuckFrom start goal (fun a => !a.isGen)
  | .healFromAll start goal => g.firstStuckFrom start goal (fun _ => true)
  | .healEach goal => Id.run do
    for i in [0:p.N] do
      match g.firstStuck goal (fun a => !a.isGen && a.actor != some i) with
      | some c => return some c
      | none => pure ()
    return none

end Dns
