import U4V24EveryTrueExternalGroupHasTheActualOwnedDeficitMinusItsWholeDiagonalAndCrossRowParameterCostDec27
import U4OriginalOneCommonIndependentMarkTableCannotPayTheActualProjectiveOwnerAndAllGenuineGroupSurplusCountsDec27
namespace RectangularH3.PaperPencil
open Matrix IntermediateField V24GroupRowsDec27
open scoped BigOperators Classical
noncomputable section

/-- The external group proofs are actually consumed on one original
independent coordinate table. A single candidate form, with its one
normalized projective cell removed and its true coefficients in the
same internal-mark generated field, would then contradict that table's
actual algebraic independence. No supplied group quota or receiver
rank is assumed here: the good/bad stage theorem gives every Q. The
still-precise premises are the original owned-field-normalized form and
the real full diagonal/cross equations and contraction rank lower bound. -/
theorem v24_native_no_kernel_local_candidate_has_no_room_for_the_actual_independent_groups_dec27
    {E : Type} [Field E] [Algebra ℂ E] {B C k groups e G p N : ℕ}
    (he:0<e)(e3:e≤3)(pstrong:2*G+3≤p)
    (size:Fin groups→ℕ)(pos:∀ i,0<size i)(upper:∀ i,size i≤G)
    (pay:∀i,e+size i-1≤B+C)
    (z:V24LocalActualMarkLabelsDec27 B C k groups size→E)
    (ind:AlgebraicIndependent ℂ z)
    (P:Finset E)(pcard:P.card+1≤N)
    (F:Fin e→Matrix (Fin C) (Fin B) E)
    (mem:∀t u v,F t u v∈IntermediateField.adjoin ℂ
      (((Finset.univ.image (fun l:Fin k×(Fin B⊕Fin C)=>z (.inl l)))∪P:Finset E):Set E))
    (rowsZero:∀ (i:Fin groups)(j:Fin (size i)),
      (actualRowMatrix he F (fun q b=>z (.inr ⟨i,(q,.inl b)⟩)) j).mulVec
         (fun c=>z (.inr ⟨i,(j,.inr c)⟩))=0)
    (minrank:∀ξ:Fin e→E,ξ≠0→p≤(contraction F ξ).rank)
    (charge:N≤∑ i,size i*(e+size i-1)) : False := by
  classical
  let O:Finset E:=Finset.univ.image (fun l:Fin k×(Fin B⊕Fin C)=>z (.inl l))
  let T:=O∪P
  have every (i:Fin groups) : ∃ Q:Finset E,
      Q.card≤size i*(B+C)-size i*(e+size i-1) ∧
      ∀ (j:Fin (size i))(v:Fin B⊕Fin C),z (.inr ⟨i,(j,v)⟩)∈IntermediateField.adjoin ℂ
        ((T∪Q:Finset E):Set E) := by
    obtain ⟨Q,qc,qy,qz⟩:=v24_every_actual_external_group_has_the_native_total_parameter_saving_dec27
       he e3 (pos i) (upper i) pstrong T F
       (fun q b=>z (.inr ⟨i,(q,.inl b)⟩))
       (fun q c=>z (.inr ⟨i,(q,.inr c)⟩))
       mem (rowsZero i) minrank
    refine ⟨Q,?_,?_⟩
    · simpa only [show size i+e-1=e+size i-1 from by omega] using qc
    · intro j v
      rcases v with b|c
      · exact qy j b
      · exact qz j c
  choose Q qcard qmem using every
  exact v24_original_one_same_independent_mark_array_cannot_contain_a_projectively_normalized_candidate_whose_genuine_groups_pay_its_owner_dimension_dec27
    size z ind P pcard Q pay charge qcard qmem

#print axioms v24_native_no_kernel_local_candidate_has_no_room_for_the_actual_independent_groups_dec27
end
end RectangularH3.PaperPencil
