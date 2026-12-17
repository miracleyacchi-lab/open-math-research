import ProjectedTangent
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace RectangularH3.Second
open Matrix
open scoped BigOperators
private theorem of_transpose_inj {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field K] (A : Matrix I J K)
    (h : Function.Injective A.transpose.mulVec) : Function.Surjective A.mulVec := by
  obtain ⟨g, hg⟩ := A.transpose.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let B := Matrix.toLin'.symm g
  have hB : B.mulVecLin = g := by
    rw [← Matrix.toLin'_apply']
    exact Matrix.toLin'.apply_symm_apply g
  have hb : B * A.transpose = 1 := by
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_apply']
    rw [Matrix.mulVecLin_mul, hB, hg, Matrix.mulVecLin_one]
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  exact ⟨B.transpose, by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one] using congrArg Matrix.transpose hb⟩
theorem grid_of_conormal_checks {a b c r p : ℕ} [Fact p.Prime]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p)
    (z : Fin r → Fin c → ZMod p)
    (hz : ∀ T : TensorIndex a b c → ZMod p,
      (∀ t k, (∑ i : Fin a, ∑ j : Fin b, x t i * y t j * T (i,j,k)) = 0) →
      (∀ t i, (∑ j : Fin b, ∑ k : Fin c, y t j * z t k * T (i,j,k)) = 0) →
      (∀ t j, (∑ i : Fin a, ∑ k : Fin c, x t i * z t k * T (i,j,k)) = 0) →
      T = 0) : GridSpan a b c r := by
  apply grid_of_complex
  apply complexSpan_of_mod_tangent x y z
  apply of_transpose_inj
  change Function.Injective (tangentMatrix x y z).transpose.mulVecLin
  refine LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr ?_)
  intro T hT
  change (tangentMatrix x y z).transpose.mulVec T = 0 at hT
  apply hz T
  · intro t k
    have h := congrFun hT (t,.inr (.inr k))
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tangentMatrix,
      ite_mul, Finset.sum_ite_eq'] using h
  · intro t i
    have h := congrFun hT (t,.inl i)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tangentMatrix,
      ite_mul, Finset.sum_ite_eq'] using h
  · intro t j
    have h := congrFun hT (t,.inr (.inl j))
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tangentMatrix,
      ite_mul, Finset.sum_ite_eq'] using h
#print axioms grid_of_conormal_checks
variable {a b c r : ℕ} {K : Type*} [Field K]
def mixed (z : Fin r → Fin c → K) (S : Fin c → Fin a → Fin b → K)
    (t : Fin r) (i : Fin a) (j : Fin b) : K :=
  ∑ k : Fin c, z t k * S k i j
theorem grid_of_slice_checks {a b c r p : ℕ} [Fact p.Prime]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p)
    (z : Fin r → Fin c → ZMod p)
    (h : ∀ S : Fin c → Fin a → Fin b → ZMod p,
      (∀ t k, (∑ i : Fin a, ∑ j : Fin b, x t i * y t j * S k i j) = 0) →
      (∀ t i, (∑ j : Fin b, y t j * mixed z S t i j) = 0) →
      (∀ t j, (∑ i : Fin a, x t i * mixed z S t i j) = 0) →
      ∀ k i j, S k i j = 0) : GridSpan a b c r := by
  apply grid_of_conormal_checks x y z
  intro T hrad hleft hright
  let S : Fin c → Fin a → Fin b → ZMod p := fun k i j => T (i,j,k)
  have hl : ∀ t i, (∑ j : Fin b, y t j * mixed z S t i j) = 0 := by
    intro t i
    simpa only [mixed, S, Finset.mul_sum, mul_assoc] using hleft t i
  have hr : ∀ t j, (∑ i : Fin a, x t i * mixed z S t i j) = 0 := by
    intro t j
    simpa only [mixed, S, Finset.mul_sum, mul_assoc] using hright t j
  funext ⟨i,j,k⟩
  exact h S hrad hl hr k i j
#print axioms grid_of_slice_checks
end RectangularH3.Second
