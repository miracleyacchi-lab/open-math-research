import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Rows and columns are indexed by their respective removal ranks.
An off-diagonal edge may survive on only the unrestricted side of
its earlier pivot. This proves uniqueness of the determinant matching. -/
namespace RectangularH3.SparsePeeling

open scoped BigOperators

def permitted {n : ℕ} (rowFirst : Fin n → Bool) (i j : Fin n) : Prop :=
  (i < j → rowFirst i = false) ∧ (j < i → rowFirst j = true)

theorem det_eq_prod {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (rowFirst : Fin n → Bool)
    (h : ∀ i j, A i j ≠ 0 → permitted rowFirst i j) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro s _ hs
    suffices hh : (∏ i, A (s i) i) = 0 by simp [hh]
    by_contra hz
    have hn : ∀ i, A (s i) i ≠ 0 := fun i hi =>
      hz (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let S : Finset (Fin n) := Finset.univ.filter (fun i => s i ≠ i)
    have hS : S.Nonempty := by
      by_contra hh
      apply hs
      apply Equiv.ext
      intro i
      have hi : s i = i := by
        by_contra hi
        exact hh ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      simpa using hi
    let k := S.min' hS
    have hk : s k ≠ k := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hout : k < s k := by
      apply lt_of_le_of_ne _ (Ne.symm hk)
      apply S.min'_le
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, fun hh => hk (s.injective hh)⟩
    have hback : s.symm k ≠ k := by
      intro hh
      apply hk
      exact (congrArg s hh.symm).trans (s.apply_symm_apply k)
    have hin : k < s.symm k :=
      lt_of_le_of_ne (S.min'_le _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun heq => hback (heq.symm.trans (s.apply_symm_apply k))⟩)) (Ne.symm hback)
    have ha := (h (s k) k (hn k)).2 hout
    have hb : A k (s.symm k) ≠ 0 := by simpa using hn (s.symm k)
    have hc := (h k (s.symm k) hb).1 hin
    rw [ha] at hc
    contradiction
  · simp

theorem bijective {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (rowFirst : Fin n → Bool)
    (h : ∀ i j, A i j ≠ 0 → permitted rowFirst i j)
    (hd : ∀ i, A i i ≠ 0) :
    Function.Bijective A.mulVec := by
  have hu : IsUnit A.det := by
    rw [det_eq_prod A rowFirst h]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  have ha := (Matrix.isUnit_iff_isUnit_det A).mpr hu
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr ha, Matrix.mulVec_surjective_iff_isUnit.mpr ha⟩

#print axioms det_eq_prod
#print axioms bijective
end RectangularH3.SparsePeeling
