import Dns.Model

/-!
# 证明：不限规模的结论

穷举只覆盖有限参数（endpoint 数、Enactor 数、计划数都有上界）。
这里对任意参数证明两件事：
1. 题面的「初始规格」（开始时检查、只清理显著陈旧计划）在所有设计下都成立——它们挡不住反例；
2. 条件写修法（cas）在任意规模下都满足：始终可解析、不指向已清理计划、版本不倒退。
另外用 `decide` 复核几条具体反例确实可达。
-/
namespace Dns

/-- 可达性。 -/
inductive Reach (p : Params) (d : Design) : Sys → Prop
  | init : Reach p d (init p)
  | step {s a t} : Reach p d s → (a, t) ∈ succs p d s → Reach p d t

/-! ## 通用引理 -/

theorem phase_setPhase (s : Sys) (i k : Nat) (ph : Phase) :
    (s.setPhase i ph).phase k =
      if i = k then (if i < s.ens.length then ph else .idle) else s.phase k := by
  simp only [Sys.phase, Sys.setPhase, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = k
  · subst h; by_cases h2 : i < s.ens.length <;> simp [h2]
  · simp [h]

theorem nextCand_spec {p : Params} {s : Sys} {v u w : Nat} (h : nextCand p s v u = some w) :
    w + p.K < v := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  omega

/-- `continueClean` 只改 Enactor i 的阶段（变成合法的 cleaning 或 idle）和租约。 -/
theorem continueClean_cases (p : Params) (s : Sys) (i v u : Nat) :
    (∃ w, w + p.K < v ∧ continueClean p s i v u = s.setPhase i (.cleaning v w)) ∨
    (continueClean p s i v u).dns = s.dns ∧ (continueClean p s i v u).deleted = s.deleted ∧
      ∀ k, (continueClean p s i v u).phase k = (s.setPhase i .idle).phase k := by
  unfold continueClean
  split
  · next w h => exact .inl ⟨w, nextCand_spec h, rfl⟩
  · right
    simp only [toIdle, release]
    split <;> exact ⟨rfl, rfl, fun _ => rfl⟩

/-! ## 初始规格对所有设计成立 -/

/-- 阶段的局部合法性：清理中的候选一定显著陈旧。 -/
def CleanOK (p : Params) (s : Sys) : Prop :=
  ∀ k v u, s.phase k = .cleaning v u → u + p.K < v

theorem cleanOK_setPhase {p : Params} {s : Sys} {i : Nat} {ph : Phase}
    (h : CleanOK p s) (hph : ∀ v u, ph = .cleaning v u → u + p.K < v) :
    CleanOK p (s.setPhase i ph) := by
  intro k v u hk
  rw [phase_setPhase] at hk
  split at hk
  · split at hk
    · exact hph v u hk
    · cases hk
  · exact h k v u hk

theorem cleanOK_continue {p : Params} {s : Sys} {i v u : Nat} (h : CleanOK p s) :
    CleanOK p (continueClean p s i v u) := by
  rcases continueClean_cases p s i v u with ⟨w, hw, he⟩ | ⟨_, _, hph⟩
  · rw [he]; exact cleanOK_setPhase h (by intro v' u' hc; cases hc; exact hw)
  · intro k v' u' hk
    rw [hph] at hk
    exact cleanOK_setPhase h (by intro _ _ hc; cases hc) k v' u' hk

theorem cleanOK_init (p : Params) : CleanOK p (init p) := by
  intro k v u h
  simp [init, Sys.phase, List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
  split at h <;> cases h

theorem cleanOK_toIdle {p : Params} {s : Sys} {i : Nat} (h : CleanOK p s) :
    CleanOK p (toIdle s i) := by
  simp only [toIdle, release]
  split <;> exact cleanOK_setPhase h (by intro _ _ hc; cases hc)

theorem cleanOK_step {p : Params} {d : Design} {s : Sys} {a : Act} {t : Sys}
    (hs : CleanOK p s) (h : (a, t) ∈ succs p d s) :
    CleanOK p t ∧ pickNewer s a = true ∧ deleteStale p a = true := by
  simp only [succs, List.mem_append, List.mem_filterMap, List.mem_range] at h
  rcases h with (hg | ⟨i, _, hi⟩) | hx
  · split at hg
    · simp only [List.mem_singleton, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨hs, rfl, rfl⟩
    · cases hg
  · unfold stepEnactor at hi
    dsimp only at hi
    split at hi
    all_goals (repeat' split at hi)
    all_goals (try simp only [reduceCtorEq] at hi)
    all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi)
    all_goals first
      | exact ⟨cleanOK_setPhase (fun k v u hk => hs k v u hk) (by intro _ _ hc; cases hc),
          by simp only [pickNewer, decide_eq_true_eq]; omega, rfl⟩
      | exact ⟨cleanOK_setPhase (fun k v u hk => hs k v u hk) (by intro _ _ hc; cases hc), rfl, rfl⟩
      | exact ⟨cleanOK_toIdle hs, rfl, rfl⟩
      | exact ⟨cleanOK_continue (fun k v u hk => hs k v u hk), rfl, rfl⟩
      | exact ⟨cleanOK_continue (fun k v u hk => hs k v u hk), rfl,
          by simp only [deleteStale, decide_eq_true_eq]; exact hs i _ _ (by assumption)⟩
  · split at hx
    · split at hx
      · simp only [List.mem_singleton, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨hs, rfl, rfl⟩
      · cases hx
    · cases hx

theorem cleanOK_reach {p : Params} {d : Design} {s : Sys} (hr : Reach p d s) : CleanOK p s := by
  induction hr with
  | init => exact cleanOK_init p
  | step _ hst ih => exact (cleanOK_step ih hst).1

/-- 题面的两条局部规则（开始时检查版本、只清理显著陈旧计划）在任意设计、任意规模下都成立。 -/
theorem initial_spec_holds (p : Params) (d : Design) {s a t}
    (hr : Reach p d s) (h : (a, t) ∈ succs p d s) :
    pickNewer s a = true ∧ deleteStale p a = true :=
  (cleanOK_step (cleanOK_reach hr) h).2


/-! ## 条件写修法（cas）在任意规模下安全 -/

/-- 单个阶段相对于当前记录的合法性。 -/
def PhaseOK (p : Params) (dns : List (Option Nat)) : Phase → Prop
  | .idle => True
  | .applying v j => ∀ (e : Nat) (o : Option Nat), e < j → dns[e]? = some o → v ≤ ver o
  | .cleaning v u => u + p.K < v ∧ ∀ (e : Nat) (o : Option Nat), dns[e]? = some o → v ≤ ver o

theorem phaseOK_idle {p : Params} {dns : List (Option Nat)} : PhaseOK p dns .idle := by
  simp [PhaseOK]

structure CasInv (p : Params) (s : Sys) : Prop where
  len      : s.dns.length = p.E
  nonempty : ∀ (e : Nat) (o : Option Nat), s.dns[e]? = some o → o.isSome = true
  del      : ∀ u, s.isDel u = true → ∀ (e : Nat) (o : Option Nat), s.dns[e]? = some o → u < ver o
  phases   : ∀ k, PhaseOK p s.dns (s.phase k)

/-- 记录逐点不变小，则阶段合法性保持。 -/
theorem phaseOK_mono {p : Params} {d1 d2 : List (Option Nat)}
    (hm : ∀ (e : Nat) (o' : Option Nat), d2[e]? = some o' → ∃ o, d1[e]? = some o ∧ ver o ≤ ver o') :
    ∀ ph, PhaseOK p d1 ph → PhaseOK p d2 ph := by
  intro ph h
  cases ph with
  | idle => exact phaseOK_idle
  | applying v j =>
    intro e o' he h2
    obtain ⟨o, h1, hle⟩ := hm e o' h2
    exact Nat.le_trans (h e o he h1) hle
  | cleaning v u =>
    refine ⟨h.1, fun e o' h2 => ?_⟩
    obtain ⟨o, h1, hle⟩ := hm e o' h2
    exact Nat.le_trans (h.2 e o h1) hle

theorem phases_setPhase {p : Params} {s : Sys} {dns : List (Option Nat)} {i : Nat} {ph : Phase}
    (h : ∀ k, PhaseOK p dns (s.phase k)) (hph : PhaseOK p dns ph) :
    ∀ k, PhaseOK p dns ((s.setPhase i ph).phase k) := by
  intro k
  rw [phase_setPhase]
  split
  · split
    · exact hph
    · exact phaseOK_idle
  · exact h k

theorem casInv_init (p : Params) : CasInv p (init p) where
  len := by simp [init]
  nonempty := by
    intro e o h
    simp only [init, List.getElem?_replicate] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  del := by
    intro u h
    simp only [Sys.isDel, init, List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
    split at h <;> simp at h
  phases := by
    intro k
    simp only [init, Sys.phase, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> exact phaseOK_idle

/-- 把「只改阶段」的后继统一处理：记录与删除标记不变，新阶段合法。 -/
theorem casInv_setPhase {p : Params} {s : Sys} {i : Nat} {ph : Phase}
    (I : CasInv p s) (hph : PhaseOK p s.dns ph) : CasInv p (s.setPhase i ph) where
  len := I.len
  nonempty := I.nonempty
  del := I.del
  phases := phases_setPhase I.phases hph

theorem casInv_toIdle {p : Params} {s : Sys} {i : Nat} (I : CasInv p s) : CasInv p (toIdle s i) := by
  simp only [toIdle, release]
  split
  · exact { len := I.len, nonempty := I.nonempty, del := I.del,
            phases := phases_setPhase I.phases phaseOK_idle }
  · exact casInv_setPhase I phaseOK_idle

/-- `continueClean` 保持不变式：要求「所有记录 ≥ v」。 -/
theorem casInv_continue {p : Params} {s : Sys} {i v u : Nat} (I : CasInv p s)
    (hge : ∀ (e : Nat) (o : Option Nat), s.dns[e]? = some o → v ≤ ver o) :
    CasInv p (continueClean p s i v u) := by
  unfold continueClean
  split
  · next w h => exact casInv_setPhase I ⟨nextCand_spec h, hge⟩
  · exact casInv_toIdle I

theorem isDel_deletePlan {s : Sys} {u w : Nat} (h : (deletePlan s u).isDel w = true) :
    s.isDel w = true ∨ w = u := by
  simp only [Sys.isDel, deletePlan, List.getD_eq_getElem?_getD, List.getElem?_set] at h ⊢
  by_cases hu : u = w
  · exact .inr hu.symm
  · simp [hu] at h; exact .inl h

theorem casInv_step {p : Params} {s : Sys} {a : Act} {t : Sys}
    (I : CasInv p s) (h : (a, t) ∈ succs p .cas s) : CasInv p t := by
  simp only [succs, List.mem_append, List.mem_filterMap, List.mem_range] at h
  rcases h with (hg | ⟨i, _, hi⟩) | hx
  · split at hg
    · simp only [List.mem_singleton, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact { len := I.len, nonempty := I.nonempty, del := I.del, phases := I.phases }
    · cases hg
  · unfold stepEnactor at hi
    dsimp only at hi
    split at hi
    · -- idle：选取（cas 不用租约）
      next hph =>
      repeat' split at hi
      all_goals (try simp only [reduceCtorEq, Design.usesLease, Design.activeRead, Bool.false_and,
        Bool.false_eq_true] at *)
      all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi)
      exact casInv_setPhase I (by intro e o he; omega)
    · -- applying v j
      next v j hph =>
      have happ : PhaseOK p s.dns (.applying v j) := hph ▸ I.phases i
      split at hi
      · -- 还有 endpoint 要写：cas 条件写
        next hj =>
        simp only [Design.replaceTxn, Design.recheckWrite, Design.casWrite, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hi
        have hlt : j < s.dns.length := I.len ▸ hj
        obtain ⟨cur, hcur⟩ : ∃ cur, s.dns[j]? = some cur := ⟨s.dns[j], List.getElem?_eq_getElem hlt⟩
        have hgetD : s.dns.getD j none = cur := by
          simp [List.getD_eq_getElem?_getD, hcur]
        rw [hgetD] at hi
        split at hi
        · -- 写入成功
          next hv =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hmono : ∀ (e : Nat) (o' : Option Nat), (s.dns.set j (some v))[e]? = some o' →
              ∃ o, s.dns[e]? = some o ∧ ver o ≤ ver o' := by
            intro e o' he
            rw [List.getElem?_set] at he
            by_cases hje : j = e
            · subst hje
              simp [hlt] at he
              subst he
              exact ⟨cur, hcur, Nat.le_of_lt hv⟩
            · simp [hje] at he
              exact ⟨o', he, Nat.le_refl _⟩
          have I' : CasInv p { s with dns := s.dns.set j (some v) } :=
            { len := by simp [I.len]
              nonempty := by
                intro e o' he
                show o'.isSome = true
                have he' : (s.dns.set j (some v))[e]? = some o' := he
                rw [List.getElem?_set] at he'
                by_cases hje : j = e
                · subst hje; simp [hlt] at he'; subst he'; rfl
                · simp [hje] at he'; exact I.nonempty e o' he'
              del := by
                intro u hu e o' he
                obtain ⟨o, ho, hle⟩ := hmono e o' he
                exact Nat.lt_of_lt_of_le (I.del u hu e o ho) hle
              phases := fun k => phaseOK_mono hmono _ (I.phases k) }
          apply casInv_setPhase I'
          intro e o' he he'
          have he'' : (s.dns.set j (some v))[e]? = some o' := he'
          rw [List.getElem?_set] at he''
          by_cases hje : j = e
          · subst hje; simp [hlt] at he''; subst he''; exact Nat.le_refl _
          · simp [hje] at he''
            exact happ e o' (by omega) he''
        · -- 条件写被拒：说明已有 ≥ v 的版本
          next hv =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          apply casInv_setPhase I
          intro e o he he'
          by_cases hje : e = j
          · subst hje; rw [hcur] at he'; cases he'; omega
          · exact happ e o (by omega) he'
      · -- 写完：更新标记，进入清理
        next hj =>
        simp only [Design.fenced, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have I' : CasInv p { s with marker := v } :=
          { len := I.len, nonempty := I.nonempty, del := I.del, phases := I.phases }
        apply casInv_continue I'
        intro e o he
        have : e < s.dns.length := by
          rcases Nat.lt_or_ge e s.dns.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at he; cases he
        have := I.len
        exact happ e o (by omega) he
    · -- cleaning v u
      next v u hph =>
      have hcl : PhaseOK p s.dns (.cleaning v u) := hph ▸ I.phases i
      obtain ⟨huv, hge⟩ := hcl
      simp only [Design.fenced, Design.refCheck, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hi
      split at hi
      · simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact casInv_continue I hge
      · simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        -- 关键：所有记录 ≥ v > u，所以没有记录指向 u，删除计划不会清空任何 endpoint
        have hsame : ∀ e : Nat, (deletePlan s u).dns[e]? = s.dns[e]? := by
          intro e
          simp only [deletePlan, List.getElem?_map]
          cases he : s.dns[e]? with
          | none => rfl
          | some o =>
            have := hge e o he
            have hne : o ≠ some u := by
              rintro rfl; simp [ver] at this; omega
            simp [hne]
        have I' : CasInv p (deletePlan s u) :=
          { len := by simp [deletePlan, I.len]
            nonempty := by intro e o he; rw [hsame] at he; exact I.nonempty e o he
            del := by
              intro w hw e o he
              rw [hsame] at he
              rcases isDel_deletePlan hw with hw | rfl
              · exact I.del w hw e o he
              · have := hge e o he; omega
            phases := by
              intro k
              have : (deletePlan s u).phase k = s.phase k := rfl
              rw [this]
              exact phaseOK_mono (fun e o' he => ⟨o', by rw [← hsame]; exact he, Nat.le_refl _⟩)
                _ (I.phases k) }
        exact casInv_continue I' (fun e o he => hge e o (by rw [← hsame]; exact he))
  · split at hx
    · simp [Design.leaseExpires] at hx
    · cases hx

theorem casInv_reach {p : Params} {s : Sys} (hr : Reach p .cas s) : CasInv p s := by
  induction hr with
  | init => exact casInv_init p
  | step _ hst ih => exact casInv_step ih hst

/-- 条件写修法：任意 endpoint 数、Enactor 数、计划数、清理阈值下，所有 endpoint 始终可解析。 -/
theorem cas_resolvable {p : Params} {s : Sys} (hr : Reach p .cas s) : resolvable s = true := by
  have I := casInv_reach hr
  simp only [resolvable, List.all_eq_true]
  intro o ho
  obtain ⟨e, he⟩ := List.mem_iff_getElem?.1 ho
  exact I.nonempty e o he

/-- 条件写修法：任意规模下，没有记录指向已清理的计划。 -/
theorem cas_noDangling {p : Params} {s : Sys} (hr : Reach p .cas s) : noDangling s = true := by
  have I := casInv_reach hr
  simp only [noDangling, List.all_eq_true]
  intro o ho
  obtain ⟨e, he⟩ := List.mem_iff_getElem?.1 ho
  cases o with
  | none => rfl
  | some u =>
    cases hd : s.isDel u with
    | false => simp [hd]
    | true => have := I.del u hd e (some u) he; simp [ver] at this


theorem continueClean_dns (p : Params) (s : Sys) (i v u : Nat) :
    (continueClean p s i v u).dns = s.dns := by
  unfold continueClean
  split
  · rfl
  · simp only [toIdle, release]; split <;> rfl

/-- 条件写修法：任意规模下，每一步之后每个 endpoint 的版本都不变小（不会倒退，也不会被清空）。 -/
theorem cas_monotone {p : Params} {s a t} (hr : Reach p .cas s) (h : (a, t) ∈ succs p .cas s) :
    ∀ (e : Nat) (o o' : Option Nat), s.dns[e]? = some o → t.dns[e]? = some o' → ver o ≤ ver o' := by
  have I := casInv_reach hr
  intro e o o' he he'
  simp only [succs, List.mem_append, List.mem_filterMap, List.mem_range] at h
  rcases h with (hg | ⟨i, _, hi⟩) | hx
  · split at hg
    · simp only [List.mem_singleton, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [he] at he'; cases he'; exact Nat.le_refl _
    · cases hg
  · unfold stepEnactor at hi
    dsimp only at hi
    split at hi
    · repeat' split at hi
      all_goals (try simp only [reduceCtorEq, Design.usesLease, Design.activeRead, Bool.false_and,
        Bool.false_eq_true] at *)
      all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi)
      have : (s.setPhase i (.applying s.latest 0)).dns = s.dns := rfl
      rw [this, he] at he'; cases he'; exact Nat.le_refl _
    · next v j hph =>
      split at hi
      · next hj =>
        simp only [Design.replaceTxn, Design.recheckWrite, Design.casWrite, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hi
        split at hi
        · next hv =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have h2 : (s.dns.set j (some v))[e]? = some o' := he'
          rw [List.getElem?_set] at h2
          by_cases hje : j = e
          · subst hje
            have hlt : j < s.dns.length := by
              rcases Nat.lt_or_ge j s.dns.length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at he; cases he
            simp [hlt] at h2; subst h2
            have hgetD : s.dns.getD j none = o := by simp [List.getD_eq_getElem?_getD, he]
            rw [hgetD] at hv
            exact Nat.le_of_lt hv
          · simp [hje] at h2; rw [he] at h2; cases h2; exact Nat.le_refl _
        · simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have : (s.setPhase i (.applying v (j + 1))).dns = s.dns := rfl
          rw [this, he] at he'; cases he'; exact Nat.le_refl _
      · simp only [Design.fenced, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [continueClean_dns] at he'
        change s.dns[e]? = some o' at he'
        rw [he] at he'; cases he'; exact Nat.le_refl _
    · next v u hph =>
      have hcl : PhaseOK p s.dns (.cleaning v u) := hph ▸ I.phases i
      obtain ⟨huv, hge⟩ := hcl
      simp only [Design.fenced, Design.refCheck, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hi
      split at hi
      · simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [continueClean_dns, he] at he'; cases he'; exact Nat.le_refl _
      · simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [continueClean_dns] at he'
        simp only [deletePlan, List.getElem?_map, he, Option.map_some, Option.some.injEq] at he'
        have hne : o ≠ some u := by
          rintro rfl; have := hge e _ he; simp [ver] at this; omega
        simp [hne] at he'; subst he'; exact Nat.le_refl _
  · split at hx
    · simp [Design.leaseExpires] at hx
    · cases hx

/-! ## 具体反例：用 `decide` 复核确实可达 -/

theorem replay_reach {p : Params} {d : Design} :
    ∀ {s t : Sys} (as : List Act), Reach p d s → replay p d s as = some t → Reach p d t
  | _, _, [], hr, h => by simp only [replay, Option.some.injEq] at h; subst h; exact hr
  | s, _, a :: as, hr, h => by
    simp only [replay] at h
    split at h
    · next x b hb => exact replay_reach as (Reach.step hr (List.mem_of_find?_eq_some hb)) h
    · cases h

theorem witness {p : Params} {d : Design} {as : List Act} (P : Sys → Bool)
    (h : (replay p d (init p) as).map P = some false) : ∃ s, Reach p d s ∧ P s = false := by
  cases hr : replay p d (init p) as with
  | none => simp [hr] at h
  | some t => simp only [hr, Option.map_some, Option.some.injEq] at h; exact ⟨t, replay_reach as .init hr, h⟩

def small : Params := ⟨1, 2, 4, 1⟩

/-- 题面设计：A 在开始时检查通过后被推迟；B 应用新计划并清理，删掉了 A 刚写入的旧计划。 -/
def baseEmptyTrace : List Act :=
  [.gen 2, .pick 0 2, .gen 3, .gen 4, .pick 1 4, .write 1 4 0, .write 0 2 0,
   .finish 1 4, .delete 1 4 1, .delete 1 4 2]

theorem base_empty_reachable : ∃ s, Reach small .base s ∧ resolvable s = false :=
  witness (as := baseEmptyTrace) resolvable (by decide)

/-- 同一时序换个顺序：A 先写完并更新标记，B 再写完、清理。结果是空记录，且系统再无可走的一步（除非来新计划）。 -/
def baseStuckTrace : List Act :=
  [.gen 2, .pick 0 2, .gen 3, .gen 4, .pick 1 4, .write 1 4 0, .write 0 2 0,
   .finish 0 2, .finish 1 4, .delete 1 4 1, .delete 1 4 2]

theorem base_stuck_empty :
    ∃ s, Reach small .base s ∧ resolvable s = false ∧ s.marker = s.latest ∧ succs small .base s = [] := by
  have h : replay small .base (init small) baseStuckTrace =
      some { latest := 4, deleted := [false, true, true, false, false], dns := [none],
             marker := 4, lease := none, ens := [.idle, .idle] } := by decide
  exact ⟨_, replay_reach _ .init h, by decide, rfl, by decide⟩

/-- 「写前重查已应用标记」看起来像修法，但标记在整份计划写完后才更新，重查照样通过。 -/
theorem recheck_empty_reachable : ∃ s, Reach small .recheck s ∧ resolvable s = false :=
  witness (as := baseEmptyTrace) resolvable (by decide)

/-- 会过期的租约、但写入时不校验租约：A 的租约在它被推迟时过期，B 拿到租约，A 恢复后照写。 -/
theorem lease_empty_reachable : ∃ s, Reach small .lease s ∧ resolvable s = false :=
  witness (as := [.gen 2, .pick 0 2, .gen 3, .gen 4, .expire 0, .pick 1 4, .write 1 4 0,
                  .write 0 2 0, .finish 1 4, .delete 1 4 1, .delete 1 4 2]) resolvable (by decide)

/-- 清理时检查引用：不会清空记录，但旧计划的文件先被删、A 之后才写入，记录指向已不存在的计划。 -/
theorem refcheck_dangling_reachable : ∃ s, Reach small .refcheck s ∧ noDangling s = false :=
  witness (as := [.gen 2, .pick 0 2, .gen 3, .gen 4, .pick 1 4, .write 1 4 0, .finish 1 4,
                  .delete 1 4 1, .delete 1 4 2, .write 0 2 0]) noDangling (by decide)


/-! ## 阶段 B 补充：替换语义下，空记录无法被任何后续计划修复 -/

/-- 从 s 出发可达（允许 Planner 继续出新计划）。 -/
inductive ReachFrom (p : Params) (d : Design) : Sys → Sys → Prop
  | refl (s) : ReachFrom p d s s
  | step {s t a u} : ReachFrom p d s t → (a, u) ∈ succs p d t → ReachFrom p d s u

/-- 替换语义（写入必须引用当前仍存在的计划）下，e0 一旦为空，任何一步之后仍为空。 -/
theorem replace_empty_step {p : Params} {s : Sys} {a : Act} {t : Sys}
    (h0 : s.dns[0]? = some none) (h : (a, t) ∈ succs p .baseReplace s) : t.dns[0]? = some none := by
  simp only [succs, List.mem_append, List.mem_filterMap, List.mem_range] at h
  rcases h with (hg | ⟨i, _, hi⟩) | hx
  · split at hg
    · simp only [List.mem_singleton, Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg; exact h0
    · cases hg
  · unfold stepEnactor at hi
    dsimp only at hi
    split at hi
    · repeat' split at hi
      all_goals (try simp only [reduceCtorEq] at hi)
      all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi)
      all_goals first
        | exact h0
        | (simp only [Design.usesLease, Bool.false_eq_true] at *)
    · next v j hph =>
      split at hi
      · next hj =>
        simp only [Design.replaceTxn, Bool.true_and, Design.recheckWrite, Design.casWrite,
          Design.fenced, Bool.false_eq_true, ↓reduceIte] at hi
        split at hi
        · cases hi
        · next hlive =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hj0 : j ≠ 0 := by
            rintro rfl
            simp [Sys.liveRec, List.getD_eq_getElem?_getD, h0] at hlive
          show (s.dns.set j (some v))[0]? = some none
          rw [List.getElem?_set]; simp [hj0, h0]
      · simp only [Design.fenced, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [continueClean_dns]; exact h0
    · next v u hph =>
      simp only [Design.fenced, Design.refCheck, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hi
      split at hi
      · simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        rw [continueClean_dns]; exact h0
      · simp only [Option.some.injEq, Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
        rw [continueClean_dns]; simp [deletePlan, List.getElem?_map, h0]
  · split at hx
    · simp [Design.leaseExpires] at hx
    · cases hx

theorem replace_empty_forever {p : Params} {s t : Sys} (hr : ReachFrom p .baseReplace s t)
    (h0 : s.dns[0]? = some none) : t.dns[0]? = some none := by
  induction hr with
  | refl => exact h0
  | step _ hst ih => exact replace_empty_step ih hst

/-- 同一条 10 步时序在替换语义下同样可达；之后无论 Planner 再出多少计划（这里上界 10），e0 都恢复不了。 -/
theorem baseReplace_stuck_forever :
    ∃ s, Reach ⟨1, 2, 10, 1⟩ .baseReplace s ∧ s.dns[0]? = some none ∧ s.latest < 10 ∧
      ∀ t, ReachFrom ⟨1, 2, 10, 1⟩ .baseReplace s t → t.dns[0]? = some none := by
  cases hr : replay ⟨1, 2, 10, 1⟩ .baseReplace (init ⟨1, 2, 10, 1⟩) baseEmptyTrace with
  | none => exact absurd hr (by decide)
  | some s =>
    have hs : s = { latest := 4, deleted := [false, true, true, false, false, false, false, false,
                    false, false, false], dns := [none], marker := 4, lease := none,
                    ens := [.applying 2 1, .idle] } := by
      have : replay ⟨1, 2, 10, 1⟩ .baseReplace (init ⟨1, 2, 10, 1⟩) baseEmptyTrace = some
          { latest := 4, deleted := [false, true, true, false, false, false, false, false,
            false, false, false], dns := [none], marker := 4, lease := none,
            ens := [.applying 2 1, .idle] } := by decide
      rw [hr] at this; exact Option.some.inj this
    subst hs
    exact ⟨_, replay_reach _ .init hr, rfl, by decide, fun t ht => replace_empty_forever ht rfl⟩

end Dns
