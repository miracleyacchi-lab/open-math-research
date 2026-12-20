import G29LiteralCoordinateSurj
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.Packet
open Matrix
open scoped BigOperators Matrix

/-- Ordinary selected columns are literal unit columns. The shared columns
only have to be unit columns after projecting onto the omitted coordinates.
Their ordinary components are subtracted explicitly. No pivot or determinant
of the ordinary matrix is required. -/
theorem surjective_of_coordinates_and_shared {K O H J : Type*} [CommRing K]
    [Fintype O] [Fintype J] [DecidableEq O] [DecidableEq H] [DecidableEq J]
    (A : Matrix (O ⊕ H) J K) (ordinary : O → J) (shared : H → J)
    (hO : ∀ i o, A i (ordinary o) = if i = Sum.inl o then 1 else 0)
    (hH : ∀ i h, A (Sum.inr i) (shared h) = if i = h then 1 else 0)
    [Fintype H] :
    Function.Surjective A.mulVec := by
  let pre : O ⊕ H → J → K
    | .inl o => Pi.single (ordinary o) 1
    | .inr h => Pi.single (shared h) 1 -
        ∑ o : O, Pi.single (ordinary o) (A (Sum.inl o) (shared h))
  let B : Matrix J (O ⊕ H) K := Matrix.of (fun j i => pre i j)
  have he : ∀ i j, (A * B) i j = if j = i then 1 else 0 := by
    intro i j
    change (A.mulVecLin (pre j)) i = _
    cases j with
    | inl o =>
      change (A *ᵥ Pi.single (ordinary o) 1) i = _
      rw [Matrix.mulVec_single_one, Matrix.col_apply, hO]
      split_ifs <;> simp_all [eq_comm]
    | inr h =>
      change (A.mulVecLin (Pi.single (shared h) 1 -
        ∑ o : O, Pi.single (ordinary o) (A (Sum.inl o) (shared h)))) i = _
      rw [map_sub, map_sum]
      simp only [Pi.sub_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_single, Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply, hO]
      cases i with
      | inl o =>
        simp only [Sum.inl.injEq, Sum.inr_ne_inl, if_false, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ o), mul_one, sub_self]
      | inr v =>
        simp only [Sum.inr_ne_inl, Sum.inr.injEq, if_false, zero_mul, Finset.sum_const_zero,
          sub_zero, hH]
        split_ifs <;> simp_all [eq_comm]
  have hs := surjective_of_literal_coordinate_rows (A * B) id id (fun _ => rfl) he
  intro f
  obtain ⟨v,hv⟩ := hs f
  refine ⟨B.mulVec v, ?_⟩
  rw [Matrix.mulVec_mulVec, hv]

#print axioms surjective_of_coordinates_and_shared
end RectangularH3.Packet
