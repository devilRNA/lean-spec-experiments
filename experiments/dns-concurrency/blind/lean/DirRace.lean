/-
  目录发布系统：Lean 4 模型（只用 Lean 核心库，无 Mathlib）。

  与 Python 穷举模型的关系：
  * 这里的版本号 = Python 版本号 + 1（Lean 里 0 表示「入口为空」，v1 是初始已应用方案）。
  * 这里比 Python 模型更一般（行为更多）：入口数 E、阈值 G、执行器数、版本数都不设上限；
    执行器可以选取任何满足 marker < v ≤ gen 的方案（覆盖「选最新」和「选任意」两种读法）；
    执行器任意时刻可放弃或崩溃；清理按「入口记录版本 ≤ 阈值」逐条删除（按方案删除是它的子集，
    一次原子清理是若干逐条删除的组合）。方案库本身不建模——它不影响入口能否查到后端。
  * The theorems below concern this transition relation. The Python checker
    is a separate implementation with its own finite bounds and variants.


  结论（全部由 Lean 内核检查）：
    baseline_unsafe       基线（直接覆盖写）可达「入口为空」，且此时已应用标记 = 最新版本
    markerTxn_unsafe      F2「写事务内检查 v > 已应用标记」仍可达「入口为空」
    cas_latestRef_unsafe  F4 条件写 + 清理阈值按最新版本：单个执行器即可清空入口
    cas_always_nonempty   F4 条件写 + 清理阈值按自身版本 + G ≥ 1：任意规模下入口永不为空
    cas_marker_truthful   同上条件下：每个入口的记录版本 ≥ 已应用标记
    cas_no_regression     同上条件下：任何一步都不会让入口回退到更旧版本
    （后三条对 startCheck 不作假设：即使去掉「开始时检查版本」，条件写 + 按自身版本清理仍然安全）
-/

namespace DirRace

inductive Phase where
  | idle
  | apply (v k : Nat)   -- 正在应用方案 v，下一个要写的入口是 k
  | clean (v : Nat)     -- 已完成方案 v，正在清理
  | crashed
  deriving DecidableEq, Repr

structure St where
  gen    : Nat            -- 最新已生成的方案版本
  marker : Nat            -- 已应用标记
  dir    : Nat → Nat      -- 入口 e 当前生效记录所属的方案版本；0 = 查不到后端
  ph     : Nat → Phase    -- 执行器 i 的阶段

def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i then x else f j

inductive WriteMode where
  | blind      -- 基线：入口写事务直接覆盖
  | cas        -- F4：事务内比较版本，只有更新才写，否则跳过
  | markerTxn  -- F2：事务内检查 v > 已应用标记，不满足则不能写（只能放弃）
  deriving DecidableEq, Repr

structure Params where
  E : Nat            -- 入口数（入口编号 0..E-1）
  G : Nat            -- 「显著陈旧」阈值
  mode : WriteMode
  refLatest : Bool   -- 清理阈值参照：false = 自己刚应用的版本；true = 最新生成版本
  startCheck : Bool  -- 开始时是否检查 v > 已应用标记（题目明确要求 = true；false 用来说明修法不依赖它）

def writeVal : WriteMode → Nat → Nat → Nat
  | .cas, v, old => if old < v then v else old
  | _,    v, _   => v

def cleanRef (P : Params) (s : St) (v : Nat) : Nat := if P.refLatest then s.gen else v

def init : St := { gen := 1, marker := 1, dir := fun _ => 1, ph := fun _ => .idle }

inductive Step (P : Params) : St → St → Prop where
  | gen (s : St) : Step P s { s with gen := s.gen + 1 }
  | pick (s : St) (i v : Nat) :
      s.ph i = .idle → v ≤ s.gen → (P.startCheck = true → s.marker < v) →
      Step P s { s with ph := upd s.ph i (.apply v 0) }
  | write (s : St) (i v k : Nat) :
      s.ph i = .apply v k → k < P.E →
      (P.mode = .markerTxn → s.marker < v) →
      Step P s { s with dir := upd s.dir k (writeVal P.mode v (s.dir k)),
                        ph  := upd s.ph i (.apply v (k + 1)) }
  | abort (s : St) (i v k : Nat) :
      s.ph i = .apply v k →
      Step P s { s with ph := upd s.ph i .idle }
  | finish (s : St) (i v : Nat) :
      s.ph i = .apply v P.E →
      Step P s { s with marker := max s.marker v, ph := upd s.ph i (.clean v) }
  | cleanRec (s : St) (i v e : Nat) :
      s.ph i = .clean v → s.dir e ≠ 0 → s.dir e + P.G ≤ cleanRef P s v →
      Step P s { s with dir := upd s.dir e 0 }
  | cleanDone (s : St) (i v : Nat) :
      s.ph i = .clean v →
      Step P s { s with ph := upd s.ph i .idle }
  | crash (s : St) (i : Nat) :
      Step P s { s with ph := upd s.ph i .crashed }

inductive Reachable (P : Params) : St → Prop where
  | init : Reachable P init
  | step {s t : St} : Reachable P s → Step P s t → Reachable P t

/-! ## 反例：具体执行序列，由内核逐步检查每个守卫 -/

def Pbase : Params := { E := 2, G := 2, mode := .blind, refLatest := false, startCheck := true }

/-- 基线：E0 拿到 v2(=Python v1) 后变慢；E1 应用 v4(=Python v3) 并清理；E0 的旧写落在两者之间。 -/
theorem baseline_unsafe :
    ∃ s, Reachable Pbase s ∧ s.dir 0 = 0 ∧ s.marker = 4 ∧ s.gen = 4 := by
  have r1 := Reachable.step (P := Pbase) Reachable.init (Step.gen init)
  have r2 := Reachable.step r1 (Step.pick _ 0 2 rfl (by decide) (fun _ => by decide))
  have r3 := Reachable.step r2 (Step.gen _)
  have r4 := Reachable.step r3 (Step.gen _)
  have r5 := Reachable.step r4 (Step.pick _ 1 4 rfl (by decide) (fun _ => by decide))
  have r6 := Reachable.step r5 (Step.write _ 1 4 0 rfl (by decide) (by decide))
  have r7 := Reachable.step r6 (Step.write _ 0 2 0 rfl (by decide) (by decide))
  have r8 := Reachable.step r7 (Step.write _ 1 4 1 rfl (by decide) (by decide))
  have r9 := Reachable.step r8 (Step.finish _ 1 4 rfl)
  have r10 := Reachable.step r9 (Step.cleanRec _ 1 4 0 rfl (by decide) (by decide))
  exact ⟨_, r10, rfl, rfl, rfl⟩

def Pmarker : Params := { E := 2, G := 2, mode := .markerTxn, refLatest := false, startCheck := true }

/-- F2：写事务里检查「v > 已应用标记」——同一条时序照样把入口清空，
    因为 E0 写 e0 时 E1 还没「完成」，标记仍是 1。 -/
theorem markerTxn_unsafe :
    ∃ s, Reachable Pmarker s ∧ s.dir 0 = 0 ∧ s.marker = 4 := by
  have r1 := Reachable.step (P := Pmarker) Reachable.init (Step.gen init)
  have r2 := Reachable.step r1 (Step.pick _ 0 2 rfl (by decide) (fun _ => by decide))
  have r3 := Reachable.step r2 (Step.gen _)
  have r4 := Reachable.step r3 (Step.gen _)
  have r5 := Reachable.step r4 (Step.pick _ 1 4 rfl (by decide) (fun _ => by decide))
  have r6 := Reachable.step r5 (Step.write _ 1 4 0 rfl (by decide) (fun _ => by decide))
  have r7 := Reachable.step r6 (Step.write _ 0 2 0 rfl (by decide) (fun _ => by decide))
  have r8 := Reachable.step r7 (Step.write _ 1 4 1 rfl (by decide) (fun _ => by decide))
  have r9 := Reachable.step r8 (Step.finish _ 1 4 rfl)
  have r10 := Reachable.step r9 (Step.cleanRec _ 1 4 0 rfl (by decide) (by decide))
  exact ⟨_, r10, rfl, rfl⟩

def PcasLatest : Params := { E := 2, G := 2, mode := .cas, refLatest := true, startCheck := true }

/-- F4 条件写，但清理阈值按「最新生成版本 − G」：只有一个执行器 E0 也会清空自己刚写的入口。 -/
theorem cas_latestRef_unsafe :
    ∃ s, Reachable PcasLatest s ∧ s.dir 0 = 0 ∧ s.dir 1 = 0 := by
  have r1 := Reachable.step (P := PcasLatest) Reachable.init (Step.gen init)
  have r2 := Reachable.step r1 (Step.pick _ 0 2 rfl (by decide) (fun _ => by decide))
  have r3 := Reachable.step r2 (Step.gen _)
  have r4 := Reachable.step r3 (Step.gen _)
  have r5 := Reachable.step r4 (Step.write _ 0 2 0 rfl (by decide) (by decide))
  have r6 := Reachable.step r5 (Step.write _ 0 2 1 rfl (by decide) (by decide))
  have r7 := Reachable.step r6 (Step.finish _ 0 2 rfl)
  have r8 := Reachable.step r7 (Step.cleanRec _ 0 2 0 rfl (by decide) (by decide))
  have r9 := Reachable.step r8 (Step.cleanRec _ 0 2 1 rfl (by decide) (by decide))
  exact ⟨_, r9, rfl, rfl⟩

/-! ## 证明：F4 条件写 + 清理阈值按自身版本 + G ≥ 1，对任意规模安全 -/

/-- 归纳不变式：
    (1) 每个入口非空；(2) 入口版本 ≥ 已应用标记；
    (3) 正在应用 v、已经走过入口 e 的执行器：入口 e 的版本 ≥ v；
    (4) 正在清理 v 的执行器：所有入口版本 ≥ v（它已经走完所有入口）。 -/
def Inv (P : Params) (s : St) : Prop :=
  (∀ e, e < P.E → 1 ≤ s.dir e) ∧
  (∀ e, e < P.E → s.marker ≤ s.dir e) ∧
  (∀ i v k e, s.ph i = .apply v k → e < k → e < P.E → v ≤ s.dir e) ∧
  (∀ i v e, s.ph i = .clean v → e < P.E → v ≤ s.dir e)

theorem upd_eq {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by
  simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]

theorem cas_write_ge (r : Nat → Nat) (k v e : Nat) :
    r e ≤ upd r k (writeVal .cas v (r k)) e := by
  by_cases h : e = k
  · subst h
    rw [upd_eq]
    simp only [writeVal]
    split <;> omega
  · rw [upd_ne _ _ h]
    exact Nat.le_refl _

theorem cas_write_at (r : Nat → Nat) (k v : Nat) :
    v ≤ upd r k (writeVal .cas v (r k)) k := by
  rw [upd_eq]
  simp only [writeVal]
  split <;> omega

theorem inv_init (P : Params) : Inv P init := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e _; simp [init]
  · intro e _; simp [init]
  · intro i v k e h; simp [init] at h
  · intro i v e h; simp [init] at h

/-- 只改了执行器 i 的阶段、且新阶段不是 apply/clean 时，(3)(4) 保持。 -/
theorem ph_idleish {P : Params} {s : St} {i : Nat} {p : Phase}
    (hp1 : ∀ v k, p ≠ .apply v k) (hp2 : ∀ v, p ≠ .clean v)
    (h3 : ∀ i v k e, s.ph i = .apply v k → e < k → e < P.E → v ≤ s.dir e)
    (h4 : ∀ i v e, s.ph i = .clean v → e < P.E → v ≤ s.dir e) :
    (∀ j v k e, upd s.ph i p j = .apply v k → e < k → e < P.E → v ≤ s.dir e) ∧
    (∀ j v e, upd s.ph i p j = .clean v → e < P.E → v ≤ s.dir e) := by
  constructor
  · intro j v k e hj he hE
    by_cases hji : j = i
    · subst hji; (try dsimp only at hj); rw [upd_eq] at hj; exact absurd hj (hp1 v k)
    · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj; exact h3 j v k e hj he hE
  · intro j v e hj hE
    by_cases hji : j = i
    · subst hji; (try dsimp only at hj); rw [upd_eq] at hj; exact absurd hj (hp2 v)
    · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj; exact h4 j v e hj hE

theorem inv_step (P : Params) (hG : 1 ≤ P.G) (hm : P.mode = .cas) (hr : P.refLatest = false)
    {s t : St} (hi : Inv P s) (hs : Step P s t) : Inv P t := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  cases hs with
  | gen => exact ⟨h1, h2, h3, h4⟩
  | pick i v hph _ _ =>
    refine ⟨h1, h2, ?_, ?_⟩
    · intro j v' k' e hj he hE
      by_cases hji : j = i
      · subst hji; (try dsimp only at hj); rw [upd_eq] at hj; cases hj; omega
      · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj; exact h3 j v' k' e hj he hE
    · intro j v' e hj hE
      by_cases hji : j = i
      · subst hji; (try dsimp only at hj); rw [upd_eq] at hj; cases hj
      · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj; exact h4 j v' e hj hE
  | write i v k hph hk _ =>
    simp only [hm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he; exact Nat.le_trans (h1 e he) (cas_write_ge _ _ _ _)
    · intro e he; exact Nat.le_trans (h2 e he) (cas_write_ge _ _ _ _)
    · intro j v' k' e hj he hE
      by_cases hji : j = i
      · subst hji
        (try dsimp only at hj); rw [upd_eq] at hj
        cases hj
        by_cases hek : e = k
        · subst hek; exact cas_write_at _ _ _
        · exact Nat.le_trans (h3 j v k e hph (by omega) hE) (cas_write_ge _ _ _ _)
      · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj
        exact Nat.le_trans (h3 j v' k' e hj he hE) (cas_write_ge _ _ _ _)
    · intro j v' e hj hE
      by_cases hji : j = i
      · subst hji; (try dsimp only at hj); rw [upd_eq] at hj; cases hj
      · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj
        exact Nat.le_trans (h4 j v' e hj hE) (cas_write_ge _ _ _ _)
  | abort i v k _ =>
    have := ph_idleish (P := P) (s := s) (i := i) (p := .idle)
      (by intro v k h; cases h) (by intro v h; cases h) h3 h4
    exact ⟨h1, h2, this.1, this.2⟩
  | finish i v hph =>
    refine ⟨h1, ?_, ?_, ?_⟩
    · intro e he
      have a := h2 e he
      have b := h3 i v P.E e hph he he
      show max s.marker v ≤ s.dir e
      rw [Nat.max_def]; split <;> omega
    · intro j v' k' e hj he hE
      by_cases hji : j = i
      · subst hji; (try dsimp only at hj); rw [upd_eq] at hj; cases hj
      · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj; exact h3 j v' k' e hj he hE
    · intro j v' e hj hE
      by_cases hji : j = i
      · subst hji; (try dsimp only at hj); rw [upd_eq] at hj; cases hj
        exact h3 _ _ P.E e hph hE hE
      · (try dsimp only at hj); rw [upd_ne _ _ hji] at hj; exact h4 j v' e hj hE
  | cleanRec i v e0 hph hne hle =>
    -- 关键：正在清理 v 的执行器已经保证所有入口 ≥ v，而阈值是 v − G < v，所以删不到任何入口。
    have hout : ¬ e0 < P.E := by
      intro he0
      have a := h4 i v e0 hph he0
      have hle' : s.dir e0 + P.G ≤ v := by simpa [cleanRef, hr] using hle
      omega
    have keep : ∀ e, e < P.E → upd s.dir e0 0 e = s.dir e := by
      intro e he
      exact upd_ne _ _ (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he; show 1 ≤ upd s.dir e0 0 e; rw [keep e he]; exact h1 e he
    · intro e he; show s.marker ≤ upd s.dir e0 0 e; rw [keep e he]; exact h2 e he
    · intro j v' k' e hj he hE; show v' ≤ upd s.dir e0 0 e; rw [keep e hE]; exact h3 j v' k' e hj he hE
    · intro j v' e hj hE; show v' ≤ upd s.dir e0 0 e; rw [keep e hE]; exact h4 j v' e hj hE
  | cleanDone i v _ =>
    have := ph_idleish (P := P) (s := s) (i := i) (p := .idle)
      (by intro v k h; cases h) (by intro v h; cases h) h3 h4
    exact ⟨h1, h2, this.1, this.2⟩
  | crash i =>
    have := ph_idleish (P := P) (s := s) (i := i) (p := .crashed)
      (by intro v k h; cases h) (by intro v h; cases h) h3 h4
    exact ⟨h1, h2, this.1, this.2⟩

theorem cas_inv (P : Params) (hG : 1 ≤ P.G) (hm : P.mode = .cas) (hr : P.refLatest = false)
    {s : St} (h : Reachable P s) : Inv P s := by
  induction h with
  | init => exact inv_init P
  | step _ hs ih => exact inv_step P hG hm hr ih hs

/-- B1：任意入口数、执行器数、版本数下，入口永不为空。 -/
theorem cas_always_nonempty (P : Params) (hG : 1 ≤ P.G) (hm : P.mode = .cas)
    (hr : P.refLatest = false) {s : St} (h : Reachable P s) :
    ∀ e, e < P.E → s.dir e ≠ 0 := by
  intro e he
  have := (cas_inv P hG hm hr h).1 e he
  omega

/-- B3：已应用标记如实——目录不落后于标记。 -/
theorem cas_marker_truthful (P : Params) (hG : 1 ≤ P.G) (hm : P.mode = .cas)
    (hr : P.refLatest = false) {s : St} (h : Reachable P s) :
    ∀ e, e < P.E → s.marker ≤ s.dir e :=
  (cas_inv P hG hm hr h).2.1

/-- B2：任何一步都不会让入口回退。 -/
theorem cas_no_regression (P : Params) (hG : 1 ≤ P.G) (hm : P.mode = .cas)
    (hr : P.refLatest = false) {s t : St} (h : Reachable P s) (hs : Step P s t) :
    ∀ e, e < P.E → s.dir e ≤ t.dir e := by
  have hi := cas_inv P hG hm hr h
  obtain ⟨h1, h2, h3, h4⟩ := hi
  intro e he
  cases hs with
  | write i v k _ _ _ =>
    show s.dir e ≤ upd s.dir k (writeVal P.mode v (s.dir k)) e
    simp only [hm]; exact cas_write_ge _ _ _ _
  | cleanRec i v e0 hph _ hle =>
    show s.dir e ≤ upd s.dir e0 0 e
    by_cases h0 : e = e0
    · subst h0
      have a := h4 i v e hph he
      have hle' : s.dir e + P.G ≤ v := by simpa [cleanRef, hr] using hle
      omega
    · rw [upd_ne _ _ h0]; exact Nat.le_refl _
  | gen => exact Nat.le_refl _
  | pick => exact Nat.le_refl _
  | abort => exact Nat.le_refl _
  | finish => exact Nat.le_refl _
  | cleanDone => exact Nat.le_refl _
  | crash => exact Nat.le_refl _

/-- 反面：G = 0 时即使条件写也不安全（清理会删掉自己刚写的版本）。 -/
theorem cas_G0_unsafe :
    ∃ s, Reachable { E := 1, G := 0, mode := .cas, refLatest := false, startCheck := true } s ∧ s.dir 0 = 0 := by
  have r1 := Reachable.step (P := { E := 1, G := 0, mode := .cas, refLatest := false, startCheck := true })
    Reachable.init (Step.gen init)
  have r2 := Reachable.step r1 (Step.pick _ 0 2 rfl (by decide) (fun _ => by decide))
  have r3 := Reachable.step r2 (Step.write _ 0 2 0 rfl (by decide) (by decide))
  have r4 := Reachable.step r3 (Step.finish _ 0 2 rfl)
  have r5 := Reachable.step r4 (Step.cleanRec _ 0 2 0 rfl (by decide) (by decide))
  exact ⟨_, r5, rfl⟩

end DirRace

-- 打印各定理依赖的公理（应只出现 propext / Quot.sound 等标准公理，不出现 sorryAx）
#print axioms DirRace.baseline_unsafe
#print axioms DirRace.markerTxn_unsafe
#print axioms DirRace.cas_latestRef_unsafe
#print axioms DirRace.cas_always_nonempty
#print axioms DirRace.cas_marker_truthful
#print axioms DirRace.cas_no_regression
#print axioms DirRace.cas_G0_unsafe
