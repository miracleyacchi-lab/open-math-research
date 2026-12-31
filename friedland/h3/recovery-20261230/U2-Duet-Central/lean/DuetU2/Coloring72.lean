import DuetU2.EigenConc72
import DuetU2.GoodBeta
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# 第8.41節：辺の色分けと三乗根の選び方

巡回 `π`（固定点なし）の各軌道で代表元からの位置 `pos` を取り、辺 `c → π c` を `pos c mod 2` で塗る。
同じ色の辺は三本続かない（`col_three`）。各頂点に同色の道での深さ `dep ∈ {0,1,2}` を与え、
`Δ = ω^dep`（`ω` は 1 の原始三乗根）とすると道の条件が成り立つ（`pathCond_scI`）。
-/

namespace RectangularH3.DuetU2

open Finset Function

section Pos

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n] (π : Equiv.Perm n)

/-- 軌道の代表元。 -/
noncomputable def orep (c : n) : n := rep π (Quotient.mk (Equiv.Perm.SameCycle.setoid π) c)

/-- 代表元からの位置。 -/
noncomputable def pos (c : n) : ℕ :=
  Classical.choose (exists_iterate_lt π (orep π c) c (rep_mk_sameCycle π c))

theorem pos_spec (c : n) : pos π c < minimalPeriod π (orep π c) ∧ π^[pos π c] (orep π c) = c :=
  Classical.choose_spec (exists_iterate_lt π (orep π c) c (rep_mk_sameCycle π c))

theorem orep_perm (c : n) : orep π (π c) = orep π c := by
  unfold orep
  congr 1
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl π c))

theorem pos_unique (c : n) (m : ℕ) (hm : m < minimalPeriod π (orep π c))
    (h : π^[m] (orep π c) = c) : pos π c = m :=
  iterate_inj_lt π _ (pos_spec π c).1 hm ((pos_spec π c).2.trans h.symm)

theorem pos_perm (c : n) :
    pos π (π c) = if pos π c + 1 < minimalPeriod π (orep π c) then pos π c + 1 else 0 := by
  have hs := pos_spec π c
  have hL := minimalPeriod_perm_pos π (orep π c)
  split_ifs with h
  · refine pos_unique π (π c) _ (by rw [orep_perm]; exact h) ?_
    rw [orep_perm, iterate_succ_apply', hs.2]
  · have he : pos π c + 1 = minimalPeriod π (orep π c) := by omega
    refine pos_unique π (π c) 0 (by rw [orep_perm]; exact hL) ?_
    rw [orep_perm, iterate_zero_apply]
    have := iterate_minimalPeriod (f := π) (x := orep π c)
    rw [← he, iterate_succ_apply', hs.2] at this
    exact this.symm

theorem two_le_period (hfix : ∀ c, π c ≠ c) (c : n) : 2 ≤ minimalPeriod π (orep π c) := by
  have hL := minimalPeriod_perm_pos π (orep π c)
  by_contra h
  have h1 : minimalPeriod π (orep π c) = 1 := by omega
  have := iterate_minimalPeriod (f := π) (x := orep π c)
  rw [h1, iterate_one] at this
  exact hfix _ this

/-- 辺の色。 -/
noncomputable def col (c : n) : ℕ := pos π c % 2

theorem col_lt (c : n) : col π c < 2 := Nat.mod_lt _ (by norm_num)

/-- **同じ色の辺は三本続かない。** -/
theorem col_three (hfix : ∀ c, π c ≠ c) (c : n) :
    ¬ (col π c = col π (π c) ∧ col π (π c) = col π (π (π c))) := by
  rintro ⟨h1, h2⟩
  unfold col at h1 h2
  have e1 := pos_perm π c
  have e2 := pos_perm π (π c)
  rw [orep_perm] at e2
  have h2L := two_le_period π hfix c
  generalize pos π (π (π c)) = r at e2 h2
  generalize pos π (π c) = q at e1 e2 h1 h2
  generalize pos π c = p at e1 h1
  generalize minimalPeriod π (orep π c) = L at e1 e2 h2L
  subst e1 e2
  split_ifs at h1 h2 <;> omega

end Pos

section Path

variable {k v w : ℕ}

/-- 成分の色（`0` または `1`）。 -/
noncomputable def gamC (hk : 1 ≤ k) (hw : w < v) (c : Fin v) : Fin (k + 1) :=
  ⟨col (rot hw) c, by have := col_lt (rot hw) c; omega⟩

/-- 同色の道での深さ。 -/
noncomputable def dep (hk : 1 ≤ k) (hw : w < v) (i : Fin (k + 1)) (c : Fin v) : ℕ :=
  if gamC hk hw ((rot hw).symm c) = i then
    (if gamC hk hw ((rot hw).symm ((rot hw).symm c)) = i then 2 else 1) else 0

/-- 対角成分 `ω^dep`。 -/
noncomputable def DeltaC (hk : 1 ≤ k) (hw : w < v) (ω : ℂ) : Idx k v w → ℂ
  | Sum.inl (i, c) => ω ^ dep hk hw i c
  | Sum.inr _ => 1

theorem gamC_three (hk : 1 ≤ k) (hw : w < v) (hw0 : 0 < w) (c : Fin v) :
    ¬ (gamC hk hw c = gamC hk hw (rot hw c) ∧ gamC hk hw (rot hw c) = gamC hk hw (rot hw (rot hw c))) := by
  have hfix : ∀ c, rot hw c ≠ c := fun c h => by
    have := congrArg Fin.val h
    rw [rot_val] at this
    have hc := c.2
    rcases Nat.lt_or_ge (c + w) v with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at this; omega
  rintro ⟨h1, h2⟩
  apply col_three (rot hw) hfix c
  simp only [gamC, Fin.mk.injEq] at h1 h2
  exact ⟨h1, h2⟩

theorem scI_some (hk : 1 ≤ k) (hw : w < v) {a b : Idx k v w}
    (h : scI hw (gamC hk hw) a = some b) :
    ∃ i c, a = Sum.inl (i, c) ∧ b = Sum.inl (i, rot hw c) ∧ gamC hk hw c = i := by
  rcases a with ⟨i, c⟩ | c
  · simp only [scI] at h
    split_ifs at h with hγ
    cases h
    exact ⟨i, c, rfl, rfl, hγ⟩
  · simp [scI] at h

/-- **道の条件。** -/
theorem pathCond_scI (hk : 1 ≤ k) (hw : w < v) (hw0 : 0 < w) (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    PathCond (scI hw (gamC hk hw)) (DeltaC hk hw ω) := by
  have hne : ∀ p q : ℕ, p < 3 → q < 3 → p ≠ q → ω ^ p ≠ ω ^ q := fun p q hp hq hpq h =>
    hpq (hω.pow_inj hp hq h)
  have hdep_lt : ∀ i c, dep hk hw i c < 3 := fun i c => by
    unfold dep; split_ifs <;> omega
  have h3 := gamC_three hk hw hw0
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hab hbc
    obtain ⟨i, x, rfl, rfl, hx⟩ := scI_some hk hw hab
    obtain ⟨i', y, hy1, rfl, hy⟩ := scI_some hk hw hbc
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hy1
    obtain ⟨rfl, rfl⟩ := hy1
    simp only [scI]
    rw [if_neg]
    intro hz
    exact h3 x ⟨hx.trans hy.symm, hy.trans hz.symm⟩
  · intro a b hab
    obtain ⟨i, x, rfl, rfl, hx⟩ := scI_some hk hw hab
    simp only [DeltaC]
    refine hne _ _ (hdep_lt _ _) (hdep_lt _ _) ?_
    have e1 : dep hk hw i (rot hw x) = if gamC hk hw ((rot hw).symm x) = i then 2 else 1 := by
      simp [dep, hx]
    rw [e1]
    unfold dep
    by_cases hp : gamC hk hw ((rot hw).symm x) = i
    · have hpp : ¬ gamC hk hw ((rot hw).symm ((rot hw).symm x)) = i := by
        intro hpp
        apply h3 ((rot hw).symm ((rot hw).symm x))
        simp only [Equiv.apply_symm_apply]
        exact ⟨hpp.trans hp.symm, hp.trans hx.symm⟩
      simp [hp, hpp]
    · simp [hp]
  · intro a b c hab hbc
    obtain ⟨i, x, rfl, rfl, hx⟩ := scI_some hk hw hab
    obtain ⟨i', y, hy1, rfl, hy⟩ := scI_some hk hw hbc
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hy1
    obtain ⟨rfl, rfl⟩ := hy1
    simp only [DeltaC]
    refine hne _ _ (hdep_lt _ _) (hdep_lt _ _) ?_
    have hp : ¬ gamC hk hw ((rot hw).symm x) = i := by
      intro hp
      apply h3 ((rot hw).symm x)
      simp only [Equiv.apply_symm_apply]
      exact ⟨hp.trans hx.symm, hx.trans hy.symm⟩
    have e0 : dep hk hw i x = 0 := by simp [dep, hp]
    have e2 : dep hk hw i (rot hw (rot hw x)) = 2 := by simp [dep, hx, hy]
    rw [e0, e2]; omega

theorem DeltaC_cube (hk : 1 ≤ k) (hw : w < v) (ω : ℂ) (hω : IsPrimitiveRoot ω 3) (a : Idx k v w) :
    DeltaC hk hw ω a ^ 3 = 1 := by
  rcases a with ⟨i, c⟩ | c
  · simp only [DeltaC]; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · simp [DeltaC]

end Path

end RectangularH3.DuetU2
