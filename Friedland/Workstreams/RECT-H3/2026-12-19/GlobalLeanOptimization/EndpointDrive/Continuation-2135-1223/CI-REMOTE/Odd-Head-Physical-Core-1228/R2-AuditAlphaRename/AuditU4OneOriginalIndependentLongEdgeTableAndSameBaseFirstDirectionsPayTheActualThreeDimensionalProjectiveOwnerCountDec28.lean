import U4OneOriginalIndependentLongEdgeTableAndSameBaseFirstDirectionsPayTheActualThreeDimensionalProjectiveOwnerCountDec28
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix IntermediateField
open RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open RectangularH3.PaperPencil.V24ActualLongEdgeBasisDec28
open scoped BigOperators Classical
noncomputable section
theorem audit_actual_pair_reindex_two_finite_axes_preserves_the_same_original_bilinear_value_dec28 : ∀ {E B C B' C':Type}[Field E][Fintype B][Fintype C][Fintype B'][Fintype C']
 (eb:B'≃B)(ec:C'≃C)(F:Matrix C B E)(y:B'→E)(z:C'→E), actualPair (fun j i=>F (ec j) (eb i)) y z=actualPair F (y∘eb.symm) (z∘ec.symm) := @actual_pair_reindex_two_finite_axes_preserves_the_same_original_bilinear_value_dec28
#print axioms audit_actual_pair_reindex_two_finite_axes_preserves_the_same_original_bilinear_value_dec28
theorem audit_one_original_independent_table_and_base_first_marks_supply_the_exact_original_owned_projective_parameter_field_for_three_head_dec28 : ∀ {K E:Type}[Field K][Field E][Algebra K E]{t B C groups:ℕ}(size:Fin groups→ℕ)
 (table:V24LocalActualMarkLabelsDec27 B C t groups size→E)(_ind:AlgebraicIndependent K table)
 (x:Fin t→P3 K)(_nz:∀p,x p 0≠0)(_sep:Function.Injective (fun p=>x p 1/x p 0))
 (_bt:t≤B)(_ct:t≤C)
 (F:Fin 3→Matrix (Fin C) (Fin B) E)(_live:F≠0)
 (_owned:(∀p d,actualPair (F d) (fun i=>table (.inl (p,.inl i))) (fun j=>table (.inl (p,.inr j)))=0) ∧
    (∀(p:Fin t)(w:Fin C→E),dot3 (fun d=>algebraMap K E (x p d))
      (fun d=>actualPair (F d) (fun i=>table (.inl (p,.inl i))) w)=0) ∧
    (∀(p:Fin t)(w:Fin B→E),dot3 (fun d=>algebraMap K E (x p d))
      (fun d=>actualPair (F d) w (fun j=>table (.inl (p,.inr j))))=0)), ∃c:E,c≠0 ∧ ∃P:Finset E,P.card+1≤3*B*C-t*(B+C+1) ∧
  ∀d j i,F d j i/c∈IntermediateField.adjoin K
   (((Finset.univ.image (fun p:Fin t×(Fin B⊕Fin C)=>table (.inl p)))∪P:Finset E):Set E) := @one_original_independent_table_and_base_first_marks_supply_the_exact_original_owned_projective_parameter_field_for_three_head_dec28
#print axioms audit_one_original_independent_table_and_base_first_marks_supply_the_exact_original_owned_projective_parameter_field_for_three_head_dec28
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
