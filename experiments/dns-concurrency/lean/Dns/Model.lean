/-!
# DNS 计划执行系统的有限状态模型（参照模型）

以下标注区分工作流中给出的规则和额外的建模假设。详见 docs/dns-concurrency-experiment.md。
- 【题面】工作流给出的更新或清理规则。
- 【假设】对未指明的行为所作的一种选择。

抽象层次：
- 计划只用版本号表示；endpoint 的记录内容抽象为「来自哪个计划」。
- `dns[e] = none` 表示该 endpoint 没有任何记录（客户端解析不到）。
- 「延迟、等待、重试」不建模成时间，而是建模成任意交错：
  任一 Enactor 可以在任意两步之间被无限推迟。
-/
namespace Dns

/-- 有界参数。 -/
structure Params where
  E : Nat  -- endpoint 数
  N : Nat  -- Enactor 数
  P : Nat  -- 计划版本上界（版本 1..P）
  K : Nat  -- 「显著陈旧」阈值：u + K < v 的计划 u 在应用完 v 后被清理【假设】
deriving Repr, BEq, DecidableEq, Inhabited

/-- Enactor 的局部阶段。整份计划不是原子的：每写一个 endpoint 是单独一步【题面】。 -/
inductive Phase where
  | idle
  | applying (v j : Nat)  -- 正在应用计划 v，下一个要写的 endpoint 序号是 j
  | cleaning (v u : Nat)  -- 应用完 v 之后清理，下一个要处理的旧计划是 u
deriving Repr, BEq, Hashable, DecidableEq, Inhabited

structure Sys where
  latest  : Nat                -- Planner 已生成的最新版本
  deleted : List Bool          -- deleted[u]：计划 u 已被清理（下标 0 不用）
  dns     : List (Option Nat)  -- 每个 endpoint 当前记录来自哪个计划
  marker  : Nat                -- 「当前已应用的计划」【假设：一个全局标记，写完整份计划后覆盖写入】
  lease   : Option Nat         -- 只在租约类修法里使用
  ens     : List Phase
deriving Repr, BEq, Hashable, DecidableEq, Inhabited

/-- 设计变体：`base` 是题面描述的设计，其余是候选修法。 -/
inductive Design where
  | base          -- 开始时检查一次版本，之后无条件写；清理连同关联记录一起删
  | baseMax       -- 同 base，但「已应用标记」取最大值而不是覆盖（需求歧义的另一种读法）
  | recheck       -- 每写一个 endpoint 前原子地重查 v > marker
  | refcheck      -- 清理时原子地检查：计划仍被某个 endpoint 引用就不删
  | cas           -- endpoint 事务里条件写：只在现有记录版本更旧时才写
  | casRef        -- cas + refcheck
  | lease         -- 租约互斥（会过期），写入时不校验租约
  | leaseFenced   -- 租约 + 每次写入/清理时原子校验自己仍持有租约
  | lockNoExpiry  -- 永不过期的锁
  -- 阶段 B 补充（官方复盘未说明「无法再应用后续计划」的机制，以下是两种与之相容的假设）：
  | baseReplace   -- 同 base，但 endpoint 写入是「把当前计划替换成新计划」：当前记录为空或其计划已被清理时，事务无法构造（一直重试）
  | baseActive    -- 同 base，但开始时检查要读取「当前生效的计划」（e0 上的计划）：它为空或已被清理时，检查无法进行
  | casReplace    -- 条件写 + 替换语义（检验修法在该假设下是否仍成立）
deriving Repr, BEq, DecidableEq, Inhabited

def Design.all : List Design :=
  [.base, .baseMax, .recheck, .refcheck, .cas, .casRef, .lease, .leaseFenced, .lockNoExpiry,
   .baseReplace, .baseActive, .casReplace]

def Design.name : Design → String
  | .base => "base" | .baseMax => "baseMax" | .recheck => "recheck" | .refcheck => "refcheck" | .cas => "cas"
  | .casRef => "casRef" | .lease => "lease" | .leaseFenced => "leaseFenced"
  | .lockNoExpiry => "lockNoExpiry" | .baseReplace => "baseReplace" | .baseActive => "baseActive"
  | .casReplace => "casReplace"

def Design.ofString? (s : String) : Option Design := Design.all.find? (·.name == s)

def Design.usesLease : Design → Bool
  | .lease | .leaseFenced | .lockNoExpiry => true | _ => false
def Design.leaseExpires : Design → Bool
  | .lease | .leaseFenced => true | _ => false
def Design.fenced : Design → Bool
  | .leaseFenced => true | _ => false
def Design.casWrite : Design → Bool
  | .cas | .casRef | .casReplace => true | _ => false
def Design.replaceTxn : Design → Bool
  | .baseReplace | .casReplace => true | _ => false
def Design.activeRead : Design → Bool
  | .baseActive => true | _ => false
def Design.refCheck : Design → Bool
  | .refcheck | .casRef => true | _ => false
def Design.recheckWrite : Design → Bool
  | .recheck => true | _ => false
def Design.markerMax : Design → Bool
  | .baseMax => true | _ => false

/-- 迁移标签（用于输出反例时序）。 -/
inductive Act where
  | gen (v : Nat)            -- Planner 生成计划 v
  | pick (i v : Nat)         -- Enactor i 选取计划 v（开始时的版本检查通过）
  | write (i v e : Nat)      -- Enactor i 把计划 v 写入 endpoint e
  | reject (i v e : Nat)     -- 条件写被拒（endpoint 已是更新的版本）
  | abort (i v : Nat)        -- 放弃计划 v（重查失败或租约丢失）
  | finish (i v : Nat)       -- 写完所有 endpoint，更新「已应用」标记
  | delete (i v u : Nat)     -- 清理：删除计划 u 及其关联记录
  | keep (i v u : Nat)       -- 清理：跳过 u（已被删或仍被引用）
  | expire (h : Nat)         -- 环境：持有者 h 的租约过期
deriving Repr, BEq, DecidableEq, Inhabited

def Act.actor : Act → Option Nat
  | .gen _ | .expire _ => none
  | .pick i _ | .write i _ _ | .reject i _ _ | .abort i _ | .finish i _
  | .delete i _ _ | .keep i _ _ => some i

def Act.isGen : Act → Bool
  | .gen _ => true | _ => false

def Act.isWrite : Act → Bool
  | .write .. => true | _ => false

/-! ## 基本操作 -/

def ver : Option Nat → Nat
  | none => 0
  | some v => v

def Sys.isDel (s : Sys) (u : Nat) : Bool := s.deleted.getD u false
def Sys.phase (s : Sys) (i : Nat) : Phase := s.ens.getD i .idle
def Sys.setPhase (s : Sys) (i : Nat) (ph : Phase) : Sys := { s with ens := s.ens.set i ph }
def Sys.referenced (s : Sys) (u : Nat) : Bool := s.dns.any (· == some u)
/-- 记录非空且它来自的计划还在。 -/
def Sys.liveRec (s : Sys) : Option Nat → Bool
  | some u => !s.isDel u
  | none => false

def init (p : Params) : Sys :=
  { latest := 1
    deleted := List.replicate (p.P + 1) false
    dns := List.replicate p.E (some 1)
    marker := 1
    lease := none
    ens := List.replicate p.N .idle }

/-- 释放租约（只在自己是持有者时）。 -/
def release (s : Sys) (i : Nat) : Sys :=
  if s.lease == some i then { s with lease := none } else s

def toIdle (s : Sys) (i : Nat) : Sys := release (s.setPhase i .idle) i

/-- 应用完 v 之后，下一个要处理的旧计划：≥ u、未删除、且 w + K < v【题面：清理显著陈旧的计划】。 -/
def nextCand (p : Params) (s : Sys) (v u : Nat) : Option Nat :=
  (List.range v).find? fun w => u ≤ w && 1 ≤ w && w + p.K < v && !s.isDel w

def continueClean (p : Params) (s : Sys) (i v u : Nat) : Sys :=
  match nextCand p s v u with
  | some w => s.setPhase i (.cleaning v w)
  | none => toIdle s i

/-- 删除计划 u，并删除指向 u 的记录【题面：清理涉及关联的 DNS 配置】。单个计划的删除是一个原子步【假设】。 -/
def deletePlan (s : Sys) (u : Nat) : Sys :=
  { s with deleted := s.deleted.set u true
           dns := s.dns.map fun o => if o == some u then none else o }

/-! ## 单个 Enactor 的一步 -/

def stepEnactor (p : Params) (d : Design) (s : Sys) (i : Nat) : Option (Act × Sys) :=
  match s.phase i with
  | .idle =>
    -- 【假设】选取当时最新的计划；【题面】开始时检查是否比当前已应用的更新
    let v := s.latest
    if v > s.marker then
      if d.activeRead && !s.liveRec (s.dns.getD 0 none) then none
      else if d.usesLease then
        if s.lease == none then
          some (.pick i v, { s.setPhase i (.applying v 0) with lease := some i })
        else none
      else some (.pick i v, s.setPhase i (.applying v 0))
    else none
  | .applying v j =>
    if j < p.E then
      let cur := s.dns.getD j none
      let wrote := (Act.write i v j,
        ({ s with dns := s.dns.set j (some v) } : Sys).setPhase i (.applying v (j + 1)))
      if d.replaceTxn && !s.liveRec cur then none
      else if d.recheckWrite then
        if v > s.marker then some wrote else some (.abort i v, toIdle s i)
      else if d.casWrite then
        if ver cur < v then some wrote
        else some (.reject i v j, s.setPhase i (.applying v (j + 1)))
      else if d.fenced then
        if s.lease == some i then some wrote else some (.abort i v, toIdle s i)
      else some wrote
    else
      if d.fenced && s.lease != some i then some (.abort i v, toIdle s i)
      else
        let m := if d.markerMax then max s.marker v else v
        some (.finish i v, continueClean p { s with marker := m } i v 0)
  | .cleaning v u =>
    if d.fenced && s.lease != some i then some (.abort i v, toIdle s i)
    else if s.isDel u || (d.refCheck && s.referenced u) then
      some (.keep i v u, continueClean p s i v (u + 1))
    else
      some (.delete i v u, continueClean p (deletePlan s u) i v (u + 1))

/-- 全部后继：Planner 生成新计划、任一 Enactor 走一步、租约过期（环境事件）。 -/
def succs (p : Params) (d : Design) (s : Sys) : List (Act × Sys) :=
  let g := if s.latest < p.P then [(Act.gen (s.latest + 1), { s with latest := s.latest + 1 })] else []
  let es := (List.range p.N).filterMap (stepEnactor p d s)
  let ex := match s.lease with
    | some h => if d.leaseExpires then [(Act.expire h, { s with lease := none })] else []
    | none => []
  g ++ es ++ ex

/-- 按标签重放一条轨迹（用于定理和复核反例）。 -/
def replay (p : Params) (d : Design) (s : Sys) : List Act → Option Sys
  | [] => some s
  | a :: as =>
    match (succs p d s).find? (·.1 == a) with
    | some (_, t) => replay p d t as
    | none => none

/-! ## 性质 -/

/-- 每个 endpoint 都有记录（可解析）。 -/
def resolvable (s : Sys) : Bool := s.dns.all Option.isSome
/-- 没有记录指向已被清理的计划。 -/
def noDangling (s : Sys) : Bool :=
  s.dns.all fun o => match o with
    | some u => !s.isDel u
    | none => true
/-- 最新计划不被清理。 -/
def latestAlive (s : Sys) : Bool := !s.isDel s.latest
/-- 每个 endpoint 的版本不倒退（变成空记录也算倒退）。 -/
def monoEdge (s t : Sys) : Bool := (s.dns.zip t.dns).all fun (a, b) => ver a ≤ ver b
/-- 「已应用」标记不倒退。 -/
def markerMono (s t : Sys) : Bool := s.marker ≤ t.marker
/-- 选取时版本确实更新（题面的开始时检查）。 -/
def pickNewer (s : Sys) : Act → Bool
  | .pick _ v => s.marker < v
  | _ => true
/-- 只清理显著陈旧的计划。 -/
def deleteStale (p : Params) : Act → Bool
  | .delete _ v u => u + p.K < v
  | _ => true
/-- 所有 endpoint 都指向当前最新计划。 -/
def converged (s : Sys) : Bool := s.dns.all (· == some s.latest)

end Dns
