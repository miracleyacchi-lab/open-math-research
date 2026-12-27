import U4OriginalOneActualNonzeroPairEquationDerivesOneMissingMarkCoordinateOverTheTrueCoefficientFieldDec27
import U4OriginalOneCommonIndependentMarkTableCannotPayTheActualProjectiveOwnerAndAllGenuineGroupSurplusCountsDec27
namespace RectangularH3.PaperPencil
open Matrix IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- V24 §6.126/129 first-direction kernel case: after actual owner
support and the original basis have yielded one nonzero matrix, each
true outside point gives only ONE bilinear equation. Use all outside
points as singleton groups, exactly as in the paper. No nonsingular
contraction hypothesis is imposed on the remaining matrix. -/
theorem v24_one_nonzero_matrix_of_the_true_kernel_case_cannot_pay_all_actual_outside_singletons_dec27
    {E:Type}[Field E][Algebra ℂ E] {B C k out N:ℕ} (hB:0<B)(hC:0<C)
    (z:V24LocalActualMarkLabelsDec27 B C k out (fun _=>1)→E)
    (ind:AlgebraicIndependent ℂ z)
    (P:Finset E)(pcard:P.card+1≤N)(nsmall:N≤out)
    (D:Matrix (Fin B) (Fin C) E)(nz:D≠0)
    (mem:∀i j,D i j∈IntermediateField.adjoin ℂ
      (((Finset.univ.image (fun l:Fin k×(Fin B⊕Fin C)=>z (.inl l)))∪P:Finset E):Set E))
    (pair:∀ q:Fin out,
      (∑ j:Fin C,(∑ i:Fin B,D i j*z (.inr ⟨q,(0,.inl i)⟩))*z (.inr ⟨q,(0,.inr j)⟩))=0) : False := by
  classical
  let T:Finset E:=(Finset.univ.image (fun l:Fin k×(Fin B⊕Fin C)=>z (.inl l)))∪P
  have every (q:Fin out): ∃ Q:Finset E,
      Q.card≤B+C-1 ∧
      ∀ (j:Fin 1)(v:Fin B⊕Fin C),z (.inr ⟨q,(j,v)⟩)∈IntermediateField.adjoin ℂ ((T∪Q:Finset E):Set E) := by
    obtain ⟨Q,qc,qx,qy⟩:=v24_one_true_pair_vanishing_against_one_nonzero_candidate_saves_one_actual_coordinate_dec27
      T D nz mem (fun i=>z (.inr ⟨q,(0,.inl i)⟩)) (fun j=>z (.inr ⟨q,(0,.inr j)⟩)) (pair q)
    refine ⟨Q,qc,?_⟩
    intro j v
    have e:j=0:=Subsingleton.elim _ _
    subst j
    rcases v with i|j
    · exact qx i
    · exact qy j
  choose Q qcard qmem using every
  have charge:N≤∑ i:Fin out,(1:ℕ)*(1+1-1):=by simpa using nsmall
  have pay (i:Fin out):1+1-1≤B+C:=by omega
  exact v24_original_one_same_independent_mark_array_cannot_contain_a_projectively_normalized_candidate_whose_genuine_groups_pay_its_owner_dimension_dec27
    (fun _=>1) z ind P pcard Q pay charge (by intro i;simpa using qcard i) qmem

#print axioms v24_one_nonzero_matrix_of_the_true_kernel_case_cannot_pay_all_actual_outside_singletons_dec27
end
end RectangularH3.PaperPencil
