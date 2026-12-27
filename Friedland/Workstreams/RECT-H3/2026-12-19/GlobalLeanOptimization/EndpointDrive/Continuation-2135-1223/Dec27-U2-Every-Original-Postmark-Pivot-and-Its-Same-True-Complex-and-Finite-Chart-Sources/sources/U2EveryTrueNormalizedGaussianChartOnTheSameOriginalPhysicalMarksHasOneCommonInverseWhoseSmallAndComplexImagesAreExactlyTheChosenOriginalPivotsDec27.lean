import U2AnEntireFixedOriginalIntegerMarkedProjectionCircuitLiftsThroughEveryRationalPivotWithGoodReductionAndAnyWitnessedMinorRemainsNonzeroOverTheOriginalComplexFieldDec27
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.Gale.GenuineMarkedGoodReductionDec27
open Matrix
noncomputable section
/-- A determinant with nonzero residue is a unit in the ring of paired
original values, not merely nonzero in the two unrelated fields. -/
theorem every_good_actual_marked_pivot_is_a_unit_of_the_common_chart {K k:Type}
 [Field K][CharZero K][Field k](u:markedPivotRing K k)(h:secondMarked K k u≠0):IsUnit u:=by
 let v:markedPivotRing K k:=⟨(u.val.1⁻¹,u.val.2⁻¹),inv_true_reduction u.property h⟩
 have hn:u.val.1≠0:=lift_nonzero_of_true_reduction u.property h
 have hz:u.val.2≠0:=h
 refine ⟨⟨u,v,?_,?_⟩,rfl⟩
 · apply Subtype.ext
   apply Prod.ext
   · exact mul_inv_cancel₀ hn
   · exact mul_inv_cancel₀ hz
 · apply Subtype.ext
   apply Prod.ext
   · exact inv_mul_cancel₀ hn
   · exact inv_mul_cancel₀ hz
/-- The input may itself be the result of any number of earlier original
pivot charts. Good reduction of the next minor gives the actual inverse
over the SAME paired ring, using only Mathlib's valid nonsingular inverse. -/
theorem both_images_of_one_genuine_normalized_nodal_pivot_are_the_true_inverse_in_their_original_fields
 {K k T I:Type}[Field K][CharZero K][Field k][Field T][Fintype I][DecidableEq I]
 (A:Matrix I I (markedPivotRing K k))(hit:(A.map (secondMarked K k)).det≠0)
 (f:markedPivotRing K k→+*T):
 (A⁻¹).map f=(A.map f)⁻¹:=by
 have hb:secondMarked K k A.det≠0:=by simpa only [RingHom.map_det] using hit
 have u:=every_good_actual_marked_pivot_is_a_unit_of_the_common_chart A.det hb
 have eq:=congrArg (fun t:Matrix I I (markedPivotRing K k)=>f.mapMatrix t) (Matrix.nonsing_inv_mul A u)
 have hl:((A⁻¹).map f)*(A.map f)=1:=by simpa only [map_mul,map_one] using eq
 exact (Matrix.inv_eq_left_inv hl).symm
theorem every_one_of_the_real_622_74_owner_sender_or_receiver_chart_products_keeps_its_identical_chosen_minor_in_both_fields
 {K k T I J:Type}[Field K][CharZero K][Field k][Field T][Fintype I][DecidableEq I]
 (A:Matrix I I (markedPivotRing K k))(B:Matrix I J (markedPivotRing K k))
 (h:(A.map (secondMarked K k)).det≠0)(f:markedPivotRing K k→+*T):
 (A⁻¹*B).map f=(A.map f)⁻¹*(B.map f):=by
 rw [Matrix.map_mul,both_images_of_one_genuine_normalized_nodal_pivot_are_the_true_inverse_in_their_original_fields A h f]
end
end RectangularH3.Gale.GenuineMarkedGoodReductionDec27
