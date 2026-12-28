import U4OriginalActualThreeHeadFreeCellsGenerateTheWholeProjectivelyNormalizedOwnerFormDec28
namespace RectangularH3.PaperPencil.V24ThreeInternalDec27
open IntermediateField
open scoped BigOperators Classical
noncomputable section
theorem audit_actual_three_head_free_cells_generate_all_the_same_owned_form_coefficients_dec28 : ∀ {K E:Type}[Field K][Field E][Algebra K E]{t m n:ℕ}
 (T:IntermediateField K E)(s q:Fin t→E)(_sep:Function.Injective s)
 (_sm:∀i,s i∈T)(_qm:∀i,q i∈T)
 (F:Tensor E t m n)(_ok:OwnerConditions s q F)(_free:∀p,readFree F p∈T), ∀d a b,F d a b∈T := @actual_three_head_free_cells_generate_all_the_same_owned_form_coefficients_dec28
#print axioms audit_actual_three_head_free_cells_generate_all_the_same_owned_form_coefficients_dec28
theorem audit_actual_nonzero_three_head_form_has_one_true_projective_parameter_union_at_the_original_owned_dimension_dec28 : ∀ {K E:Type}[Field K][Field E][Algebra K E]{t m n B C:ℕ}
 (O:Finset E)(s q:Fin t→E)(_sep:Function.Injective s)
 (_sm:∀i,s i∈IntermediateField.adjoin K (O:Set E))
 (_qm:∀i,q i∈IntermediateField.adjoin K (O:Set E))
 (F:Tensor E t m n)(_ok:OwnerConditions s q F)(_live:F≠0)
 (_bm:m+t=B)(_cn:n+t=C), ∃c:E,c≠0 ∧ ∃P:Finset E,
   P.card+1≤3*B*C-t*(B+C+1) ∧
   ∀d a b,F d a b/c∈IntermediateField.adjoin K ((O∪P:Finset E):Set E) := @actual_nonzero_three_head_form_has_one_true_projective_parameter_union_at_the_original_owned_dimension_dec28
#print axioms audit_actual_nonzero_three_head_form_has_one_true_projective_parameter_union_at_the_original_owned_dimension_dec28
end
end RectangularH3.PaperPencil.V24ThreeInternalDec27
