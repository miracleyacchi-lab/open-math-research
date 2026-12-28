import U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix Module
open RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open RectangularH3.PaperPencil.V24ActualLongEdgeBasisDec28
open scoped BigOperators Classical
noncomputable section
theorem audit_actual_pair_is_the_original_dot_of_the_physical_matrix_vector_contraction : ∀ {K B C:Type}[Field K][Fintype B][Fintype C]
 (F:Matrix C B K)(y:B→K)(z:C→K), actualPair F y z=dotProduct z (F.mulVec y) := @actual_pair_is_the_original_dot_of_the_physical_matrix_vector_contraction
#print axioms audit_actual_pair_is_the_original_dot_of_the_physical_matrix_vector_contraction
theorem audit_actual_frame_entry_is_the_true_physical_pair_on_its_original_basis_columns : ∀ {K B C:Type}[Field K][Fintype B][Fintype C]
 (Y:Matrix B B K)(Z:Matrix C C K)(F:Matrix C B K)(a:B)(b:C), (Z.transpose*F*Y) b a=actualPair F (Y.col a) (Z.col b) := @actual_frame_entry_is_the_true_physical_pair_on_its_original_basis_columns
#print axioms audit_actual_frame_entry_is_the_true_physical_pair_on_its_original_basis_columns
theorem audit_true_actual_head_frame_pullback_is_injective_without_any_form_dependent_basis : ∀ {K:Type}[Field K]{t m n:ℕ}
 (Y:Matrix (Ax t m) (Ax t m) K)(Z:Matrix (Ax t n) (Ax t n) K)
 (_hy:Y.det≠0)(_hz:Z.det≠0), Function.Injective (pullActualHeadFrame Y Z) := @true_actual_head_frame_pullback_is_injective_without_any_form_dependent_basis
#print axioms audit_true_actual_head_frame_pullback_is_injective_without_any_form_dependent_basis
theorem audit_the_three_original_physical_owned_arms_of_the_same_form_imply_the_actual_normalized_owner_conditions_dec28 : ∀ {K:Type}[Field K]{t m n:ℕ}
 (x:Fin t→P3 K)(y:Fin t→Ax t m→K)(z:Fin t→Ax t n→K)(F:Forms K t m n)
 (_nz:∀p,x p 0≠0)(_ok:physicalHeadConditions x y z F), RectangularH3.PaperPencil.V24ThreeInternalDec27.OwnerConditions
  (fun p=>x p 1/x p 0) (fun p=>x p 2/x p 0)
  (pullActualHeadFrame (actualFrame y) (actualFrame z) F) := @the_three_original_physical_owned_arms_of_the_same_form_imply_the_actual_normalized_owner_conditions_dec28
#print axioms audit_the_three_original_physical_owned_arms_of_the_same_form_imply_the_actual_normalized_owner_conditions_dec28
theorem audit_every_actual_physical_owned_head_subspace_obeys_the_same_original_three_dimensional_internal_finrank_bound_dec28 : ∀ {K:Type}[Field K]{t m n B C:ℕ}
 (x:Fin t→P3 K)(y:Fin t→Ax t m→K)(z:Fin t→Ax t n→K)
 (_nz:∀p,x p 0≠0)(_sep:Function.Injective (fun p=>x p 1/x p 0))
 (_hy:(actualFrame y).det≠0)(_hz:(actualFrame z).det≠0)
 (_bm:m+t=B)(_cn:n+t=C)
 (H:Submodule K (Forms K t m n)) (_owned:∀F∈H,physicalHeadConditions x y z F), Module.finrank K H+t*(B+C+1)≤3*B*C := @every_actual_physical_owned_head_subspace_obeys_the_same_original_three_dimensional_internal_finrank_bound_dec28
#print axioms audit_every_actual_physical_owned_head_subspace_obeys_the_same_original_three_dimensional_internal_finrank_bound_dec28
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
