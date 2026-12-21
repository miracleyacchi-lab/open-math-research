import X2PhysicalSegmentWeights0245
import Mathlib.LinearAlgebra.Vandermonde

/-! V24 §8.42, r=k. This is the actual vector-valued row system
with the additional α* coordinate. The Lagrange vectors at 0 and at α*
are used simultaneously, not two arbitrary rank witnesses. -/
namespace RectangularH3.X2
open scoped BigOperators
open Matrix

noncomputable def segmentCoordinates0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (αstar : K) (h y : J → K) (i : Fin n) (j : J) : K :=
  segmentWeight0245 α 0 i * h j - segmentWeight0245 α αstar i * y j

theorem segment_coordinates_moment_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α)
    (αstar : K) (h y : J → K) (r : Fin n) (j : J) :
    (∑ i, α i ^ (r : ℕ) * segmentCoordinates0245 α αstar h y i j) +
      αstar ^ (r : ℕ) * y j = (0:K) ^ (r : ℕ) * h j := by
  have key (t : K) (z : K) :
      (∑ i, α i ^ (r : ℕ) * (segmentWeight0245 α t i * z)) = t ^ (r : ℕ) * z := by
    simp_rw [← mul_assoc, mul_comm (α _ ^ (r : ℕ)) (segmentWeight0245 α t _)]
    rw [← Finset.sum_mul,segment_weight_power_0245 α hα]
  simp_rw [segmentCoordinates0245,mul_sub,Finset.sum_sub_distrib]
  rw [key,key,sub_add_cancel]

theorem segment_coordinates_unique_0245 {K J : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α)
    (αstar : K) (h y : J → K) (X : Fin n → J → K)
    (hX : ∀ (r : Fin n) (j : J),
      (∑ i, α i ^ (r : ℕ) * X i j) + αstar ^ (r : ℕ) * y j =
        (0:K) ^ (r : ℕ) * h j) :
    X = segmentCoordinates0245 α αstar h y := by
  let M := (Matrix.vandermonde α).transpose
  have hd : M.det ≠ 0 := by
    change (Matrix.vandermonde α).transpose.det ≠ 0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have hI : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  funext i j
  have he : M.mulVec (fun u => X u j) =
      M.mulVec (fun u => segmentCoordinates0245 α αstar h y u j) := by
    funext r
    change (∑ u, α u ^ (r : ℕ) * X u j) =
      ∑ u, α u ^ (r : ℕ) * segmentCoordinates0245 α αstar h y u j
    apply add_right_cancel (b := αstar ^ (r : ℕ) * y j)
    exact (hX r j).trans (segment_coordinates_moment_0245 α hα αstar h y r j).symm
  exact congrFun (hI he) i

#print axioms segment_coordinates_moment_0245
#print axioms segment_coordinates_unique_0245
end RectangularH3.X2
