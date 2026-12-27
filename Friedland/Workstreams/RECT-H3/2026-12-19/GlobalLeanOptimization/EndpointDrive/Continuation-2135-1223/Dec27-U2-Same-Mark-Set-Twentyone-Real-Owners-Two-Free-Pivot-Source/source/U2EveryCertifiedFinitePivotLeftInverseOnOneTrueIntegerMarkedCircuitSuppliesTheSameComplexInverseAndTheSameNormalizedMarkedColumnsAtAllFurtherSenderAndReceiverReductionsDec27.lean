import U2AnEntireFixedOriginalIntegerMarkedProjectionCircuitLiftsThroughEveryRationalPivotWithGoodReductionAndAnyWitnessedMinorRemainsNonzeroOverTheOriginalComplexFieldDec27MapMatrixR2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.Gale.GenuineMarkedGoodReductionDec27
open Matrix
noncomputable section
/-- Invertibility is in the *actual common subring*, so all following
rows, projections and normalizations may reuse it unchanged. -/
theorem real_unit_in_the_marked_arithmetic_ring_of_a_nonzero_reduced_entry
 {K k:Type}[Field K][CharZero K][Field k](x:markedPivotRing K k)
 (hx:secondMarked K k x≠0):IsUnit x:=by
 have hn:x.val.2≠0:=hx
 have hb:x.val.1≠0:=lift_nonzero_of_true_reduction x.property hn
 let y:markedPivotRing K k:=⟨(x.val.1⁻¹,x.val.2⁻¹),inv_true_reduction x.property hn⟩
 apply isUnit_iff_exists_inv.mpr
 use y
 apply Subtype.ext
 apply Prod.ext
 · exact mul_inv_cancel₀ hb
 · exact mul_inv_cancel₀ hn
/-- The witnessed finite LEFT inverse is itself the reduction of a
single true inverse in the common marked ring. Its complex image inverts
the same physical matrix; no characteristic-changing ring hom is used. -/
theorem a_finite_witness_for_a_fixed_marked_pivot_left_inverse_already_restores_the_same_inverse_for_both_realizations
 {K k I:Type}[Field K][CharZero K][Field k][Fintype I][DecidableEq I]
 (A:Matrix I I (markedPivotRing K k))(L:Matrix I I k)
 (e:L*(secondMarked K k).mapMatrix A=1):
 ∃B:Matrix I I (markedPivotRing K k),B*A=1 ∧ A*B=1 ∧
  (secondMarked K k).mapMatrix B=L ∧
  (firstMarked K k).mapMatrix B*(firstMarked K k).mapMatrix A=1 ∧
  (firstMarked K k).mapMatrix A*(firstMarked K k).mapMatrix B=1:=by
 have u:IsUnit ((secondMarked K k).mapMatrix A):=isUnit_iff_exists_inv'.mpr ⟨L,e⟩
 have nd:((secondMarked K k).mapMatrix A).det≠0:=(Matrix.isUnit_iff_isUnit_det.mp u).ne_zero
 have sm:secondMarked K k A.det≠0:=by simpa only [RingHom.map_det] using nd
 have un:IsUnit A.det:=real_unit_in_the_marked_arithmetic_ring_of_a_nonzero_reduced_entry A.det sm
 let B:=A⁻¹
 have ba:B*A=1:=Matrix.nonsing_inv_mul A un
 have ab:A*B=1:=Matrix.mul_nonsing_inv A un
 have abk:(secondMarked K k).mapMatrix A*(secondMarked K k).mapMatrix B=1:=by
  rw [←map_mul,ab,map_one]
 refine ⟨B,ba,ab,?_,?_,?_⟩
 · calc
    (secondMarked K k).mapMatrix B=1*(secondMarked K k).mapMatrix B:=(one_mul _).symm
    _=(L*(secondMarked K k).mapMatrix A)*(secondMarked K k).mapMatrix B:=by rw [e]
    _=L:=by rw [mul_assoc,abk,mul_one]
 · rw [←map_mul,ba,map_one]
 · rw [←map_mul,ab,map_one]
/-- Any family of targets, including all seven real free columns, is
solved by ONE common beforemarked matrix. Source coefficients remain
in the joint ring for the next physical product or determinant. -/
theorem the_original_many_native_free_columns_have_one_marked_lift_of_the_finite_witnessed_pivot_reduction
 {K k I J:Type}[Field K][CharZero K][Field k][Fintype I][DecidableEq I]
 (A:Matrix I I (markedPivotRing K k))(L:Matrix I I k)
 (e:L*(secondMarked K k).mapMatrix A=1)(R:Matrix I J (markedPivotRing K k)):
 ∃C:Matrix I J (markedPivotRing K k),A*C=R ∧ C.map (secondMarked K k)=L*R.map (secondMarked K k):=by
 obtain ⟨B,_,ab,red,_,_⟩:=a_finite_witness_for_a_fixed_marked_pivot_left_inverse_already_restores_the_same_inverse_for_both_realizations A L e
 refine ⟨B*R,?_,?_⟩
 · rw [←Matrix.mul_assoc,ab,Matrix.one_mul]
 · change (B*R).map (secondMarked K k)=_
   rw [←red,RingHom.mapMatrix_apply]
   ext i j
   simp [Matrix.mul_apply,map_sum]
end
end RectangularH3.Gale.GenuineMarkedGoodReductionDec27
