import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.BigOperators

/-! Bounded pivot charts on a fixed ambient projective space, proved
directly from minors. Row replacement also covers repeated indices. -/
namespace RectangularH3.FortyEight
open Matrix
variable {I J : Type*} [Fintype J] [DecidableEq J]

theorem bounded_entries (A : Matrix I J ℂ) (t : J → I)
    (ht : A.submatrix t id = 1)
    (hm : ∀ u : J ↪ I, Complex.normSq (A.submatrix u id).det ≤ 1)
    (i : I) (j : J) : Complex.normSq (A i j) ≤ 1 := by
  let u : J → I := Function.update t j i
  have he : A.submatrix u id = (1 : Matrix J J ℂ).updateRow j (A i) := by
    rw [← ht]
    ext k l
    by_cases e : k = j
    · subst k; simp [u]
    · simp [u,e]
  have hd : (A.submatrix u id).det = A i j := by
    rw [he]
    have hx := Matrix.det_updateRow_sum (1 : Matrix J J ℂ) j (A i)
    rwa [← Matrix.vecMul_eq_sum, Matrix.vecMul_one,Matrix.det_one,smul_eq_mul,mul_one] at hx
  rw [← hd]
  by_cases hu : Function.Injective u
  · exact hm ⟨u,hu⟩
  · unfold Function.Injective at hu
    push Not at hu
    obtain ⟨k,l,hkl,hne⟩ := hu
    have hh : (A.submatrix u id) k = (A.submatrix u id) l := by
      funext a
      simp only [Matrix.submatrix_apply,hkl]
    rw [Matrix.det_zero_of_row_eq hne hh,map_zero]
    exact zero_le_one

theorem chart_minor (A : Matrix I J ℂ) (t : J → I) (R : Matrix J J ℂ) :
    ((A * R).submatrix t id).det = (A.submatrix t id).det * R.det := by
  rw [Matrix.submatrix_mul A R t id id Function.bijective_id,
    Matrix.submatrix_id_id,Matrix.det_mul]

theorem bounded_chart (A : Matrix I J ℂ) (t : J ↪ I)
    (hn : (A.submatrix t id).det ≠ 0)
    (hm : ∀ u : J ↪ I, Complex.normSq (A.submatrix u id).det ≤
      Complex.normSq (A.submatrix t id).det) :
    ∃ R : Matrix J J ℂ, (A * R).submatrix t id = 1 ∧
      (∀ i j, Complex.normSq ((A * R) i j) ≤ 1) ∧
      (∀ u : J ↪ I, Complex.normSq ((A * R).submatrix u id).det =
        Complex.normSq (A.submatrix u id).det / Complex.normSq (A.submatrix t id).det) := by
  let Y := A.submatrix t id
  let R := Y⁻¹
  have he : (A * R).submatrix t id = 1 := by
    rw [Matrix.submatrix_mul A R t id id Function.bijective_id,Matrix.submatrix_id_id]
    exact Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hn)
  have hp := Complex.normSq_pos.mpr hn
  have hu (u : J ↪ I) : Complex.normSq ((A * R).submatrix u id).det =
      Complex.normSq (A.submatrix u id).det / Complex.normSq (A.submatrix t id).det := by
    apply (eq_div_iff hp.ne').mpr
    have htr := chart_minor A t R
    rw [he,Matrix.det_one] at htr
    rw [chart_minor,← Complex.normSq_mul, mul_assoc, mul_comm R.det,← htr,mul_one]
  refine ⟨R,he,bounded_entries (A * R) t he ?_,hu⟩
  intro u
  rw [hu,div_le_one hp]
  exact hm u

#print axioms bounded_entries
#print axioms chart_minor
#print axioms bounded_chart
end RectangularH3.FortyEight
