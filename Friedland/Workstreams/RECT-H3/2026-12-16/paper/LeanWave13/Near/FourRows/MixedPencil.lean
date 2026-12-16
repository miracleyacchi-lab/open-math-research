import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

namespace RectangularH3.OneSided
open scoped Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A common slope avoids both pencil zero sets and the denominators.
The polynomial certificate is a monic characteristic polynomial,
so its determinant is never expanded. -/
theorem two_monic_pencils (C D B E : Matrix I I ℂ)
    (hC : C.det ≠ 0) (hD : D.det ≠ 0) (avoid : Finset ℂ) :
    ∃ s : ℂ, s ∉ avoid ∧ (s • C + B).det ≠ 0 ∧ (s • D + E).det ≠ 0 := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let χ (Q A : Matrix I I ℂ) := (- (Q⁻¹ * A)).charpoly
  have hχ (Q A : Matrix I I ℂ) : χ Q A ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset
    (avoid ∪ (χ C B).roots.toFinset ∪ (χ D E).roots.toFinset)
  rw [Finset.mem_union, Finset.mem_union, not_or,not_or] at hs
  have rank (Q A : Matrix I I ℂ) (hQ : Q.det ≠ 0)
      (hx : s ∉ (χ Q A).roots.toFinset) : (s • Q + A).det ≠ 0 := by
    have hn : (χ Q A).eval s ≠ 0 := by
      intro he
      exact hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hχ Q A)).mpr he))
    have hfactor :
        s • Q + A = Q * (Matrix.scalar I s - -(Q⁻¹ * A)) := by
      rw [sub_neg_eq_add,Matrix.mul_add, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), Matrix.one_mul,
        Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]
    rw [hfactor,Matrix.det_mul]
    exact mul_ne_zero hQ (by simpa only [χ,Matrix.eval_charpoly] using hn)
  exact ⟨s,hs.1.1,rank C B hC hs.1.2,rank D E hD hs.2⟩

#print axioms two_monic_pencils
end
end RectangularH3.OneSided
