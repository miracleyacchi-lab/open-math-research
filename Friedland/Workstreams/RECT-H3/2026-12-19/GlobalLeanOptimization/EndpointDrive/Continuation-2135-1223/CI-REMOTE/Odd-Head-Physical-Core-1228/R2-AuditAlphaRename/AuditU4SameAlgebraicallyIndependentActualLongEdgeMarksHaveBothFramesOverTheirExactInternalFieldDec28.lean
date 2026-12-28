import U4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28
namespace RectangularH3.PaperPencil.V24ActualLongEdgeBasisDec28
open Matrix Module MvPolynomial IntermediateField
open scoped BigOperators Classical
noncomputable section
theorem audit_actual_independent_original_long_edge_coordinates_have_the_true_nonzero_frame_determinant : ∀ {K E J:Type}[Field K][Field E][Algebra K E]{t m:ℕ}
 (x:J→E)(_ind:AlgebraicIndependent K x)(slot:(Fin t×Ax t m)↪J), (actualFrame (fun p i=>x (slot (p,i)))).det≠0 := @actual_independent_original_long_edge_coordinates_have_the_true_nonzero_frame_determinant
#print axioms audit_actual_independent_original_long_edge_coordinates_have_the_true_nonzero_frame_determinant
theorem audit_actual_original_independent_marks_supply_the_real_frame_and_basis_over_their_own_internal_field : ∀ {K E J:Type}[Field K][Field E][Algebra K E]{t m:ℕ}
 (x:J→E)(_ind:AlgebraicIndependent K x)(slot:(Fin t×Ax t m)↪J)
 (T:IntermediateField K E)(mem:∀p i,x (slot (p,i))∈T), let y:=actualInternalPointOver T (fun p i=>x (slot (p,i))) mem
 (actualFrame y).det≠0 ∧
 ∃Y:Basis (Ax t m) T (Ax t m→T),
   (∀p i,((Y (.inl p) i:T):E)=x (slot (p,i)))∧
   (∀u i,((Y (.inr u) i:T):E)=if i=.inr u then 1 else 0) := @actual_original_independent_marks_supply_the_real_frame_and_basis_over_their_own_internal_field
#print axioms audit_actual_original_independent_marks_supply_the_real_frame_and_basis_over_their_own_internal_field
theorem audit_the_same_actual_independent_long_edge_marks_supply_both_real_ordered_bases_over_exactly_the_owned_pair_field_dec28 : ∀ {K E J:Type}[Field K][Field E][Algebra K E]{t m n:ℕ}
 (x:J→E)(_ind:AlgebraicIndependent K x)
 (sy:(Fin t×Ax t m)↪J)(sz:(Fin t×Ax t n)↪J), let T:=IntermediateField.adjoin K (bothActualInternalCoordinates x sy sz)
 ∃(Y:Basis (Ax t m) T (Ax t m→T))(Z:Basis (Ax t n) T (Ax t n→T)),
   (∀p i,((Y (.inl p) i:T):E)=x (sy (p,i)))∧
   (∀p i,((Z (.inl p) i:T):E)=x (sz (p,i)))∧
   (∀u i,((Y (.inr u) i:T):E)=if i=.inr u then 1 else 0)∧
   (∀u i,((Z (.inr u) i:T):E)=if i=.inr u then 1 else 0) := @the_same_actual_independent_long_edge_marks_supply_both_real_ordered_bases_over_exactly_the_owned_pair_field_dec28
#print axioms audit_the_same_actual_independent_long_edge_marks_supply_both_real_ordered_bases_over_exactly_the_owned_pair_field_dec28
end
end RectangularH3.PaperPencil.V24ActualLongEdgeBasisDec28
