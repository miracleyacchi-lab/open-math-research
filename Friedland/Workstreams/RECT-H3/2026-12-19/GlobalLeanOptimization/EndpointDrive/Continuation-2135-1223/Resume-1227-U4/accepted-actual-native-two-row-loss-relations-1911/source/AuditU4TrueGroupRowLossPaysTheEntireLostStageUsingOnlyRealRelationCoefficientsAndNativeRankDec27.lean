import U4TrueGroupRowLossPaysTheEntireLostStageUsingOnlyRealRelationCoefficientsAndNativeRankDec27
namespace RectangularH3.PaperPencil
open Matrix IntermediateField
open scoped BigOperators Classical
noncomputable section
theorem audit_v24_known_contraction_and_one_genuine_prior_row_relation_save_the_required_native_coordinates_dec27
    {K E : Type}[Field K][Field E][Algebra K E] {B C m cost p : ℕ}
    (P : Finset E) (A : Matrix (Fin C) (Fin B) E)
    (prev : Fin m→Fin C→E) (v : Fin B→E) (coef : Fin m→E)
    (amem : ∀ i j,A i j∈IntermediateField.adjoin K (P:Set E))
    (pmem : ∀ i j,prev i j∈IntermediateField.adjoin K (P:Set E))
    (actual : A.mulVec v=(fun i=>∑ j:Fin m,coef j*prev j i))
    (lower : p≤A.rank) (budget : m+cost≤p) :
    ∃ Q:Finset E,Q.card≤B-cost ∧
      ∀ i,v i∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := v24_known_contraction_and_one_genuine_prior_row_relation_save_the_required_native_coordinates_dec27 P A prev v coef amem pmem actual lower budget
#print axioms audit_v24_known_contraction_and_one_genuine_prior_row_relation_save_the_required_native_coordinates_dec27
theorem audit_v24_normalized_actual_diagonal_contraction_and_one_original_prior_row_relation_pay_a_whole_bad_stage_dec27
    {K E : Type}[Field K][Field E][Algebra K E] {B C m e cost p : ℕ}
    (P : Finset E) (F : Fin e→Matrix (Fin C) (Fin B) E)
    (prev : Fin m→Fin C→E) (v : Fin B→E) (coef : Fin m→E)
    (xi : Fin e→E) (j0 : Fin e) (norm : xi j0=1)
    (fmem : ∀ t i j,F t i j∈IntermediateField.adjoin K (P:Set E))
    (pmem : ∀ i j,prev i j∈IntermediateField.adjoin K (P:Set E))
    (actual : Matrix.mulVec ((fun i j=>∑ t:Fin e,xi t*F t i j) : Matrix (Fin C) (Fin B) E) v
      =(fun i=>∑ j:Fin m,coef j*prev j i))
    (lower : p≤Matrix.rank ((fun i j=>∑ t:Fin e,xi t*F t i j) : Matrix (Fin C) (Fin B) E))
    (budget : (e-1)+m+cost≤p) :
    ∃ Q:Finset E,Q.card≤B-cost ∧
      ∀ i,v i∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := v24_normalized_actual_diagonal_contraction_and_one_original_prior_row_relation_pay_a_whole_bad_stage_dec27 P F prev v coef xi j0 norm fmem pmem actual lower budget
#print axioms audit_v24_normalized_actual_diagonal_contraction_and_one_original_prior_row_relation_pay_a_whole_bad_stage_dec27
end
end RectangularH3.PaperPencil
