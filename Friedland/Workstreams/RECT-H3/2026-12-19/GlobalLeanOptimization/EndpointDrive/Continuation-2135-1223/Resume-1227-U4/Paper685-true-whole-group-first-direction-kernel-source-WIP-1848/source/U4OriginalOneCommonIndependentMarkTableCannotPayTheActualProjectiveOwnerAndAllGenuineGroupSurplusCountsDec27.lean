import U2AnyFixedTableOfAlgebraicallyIndependentOriginalSenderMarkCoordinatesCostsItsFullNumberOfGeneratorsOverItsActuallyPrescribedFieldDec26
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
namespace RectangularH3.PaperPencil
open IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- Move the internal coefficient field back into the single global
parameter budget; do not count the owned marks twice or allow unrelated
parameter fields for different outside groups. -/
theorem v24_adjoin_over_the_actual_internal_coefficient_field_is_contained_in_one_global_parameter_union_dec27
    {K E:Type}[Field K][Field E][Algebra K E]
    (P Q:Finset E) {x:E}
    (mem:x∈IntermediateField.adjoin (IntermediateField.adjoin K (P:Set E)) (Q:Set E)) :
    x∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := by
  classical
  let F:=IntermediateField.adjoin K (P:Set E)
  let S:=IntermediateField.adjoin K ((P∪Q:Finset E):Set E)
  have incl:F≤S:=IntermediateField.adjoin.mono _ _ _ (fun _ h=>Finset.mem_union_left _ h)
  let S' := IntermediateField.extendScalars incl
  have incl' : IntermediateField.adjoin F (Q:Set E)≤S':=IntermediateField.adjoin_le_iff.mpr
    (fun t ht=>IntermediateField.subset_adjoin K _ (Finset.mem_union_right _ ht))
  exact incl' mem

/-- Same already accepted generator bound, on literal original labels
rather than an unrelated finite cardinal enumeration. -/
theorem v24_independent_table_of_literal_labels_requires_its_full_cardinality_in_one_generated_field_dec27
    {K E J:Type}[Field K][Field E][Algebra K E][Fintype J]
    (z:J→E)(ind:AlgebraicIndependent K z)(P:Finset E)
    (mem:∀j,z j∈IntermediateField.adjoin K (P:Set E)) :
    Fintype.card J≤P.card := by
  classical
  let e:=Fintype.equivFin J
  exact RectangularH3.Gale.u2_an_original_independent_receiver_table_cannot_lie_in_the_field_generated_by_fewer_actual_complex_coordinates_than_its_own_length_dec26
    (z ∘ e.symm) (ind.comp e.symm e.symm.injective) P (fun i=>mem (e.symm i))

abbrev V24LocalActualMarkLabelsDec27 (B C k groups:ℕ)(size:Fin groups→ℕ) :=
 (Fin k×(Fin B⊕Fin C)) ⊕ (Σ i:Fin groups,Fin (size i)×(Fin B⊕Fin C))

/-- EXACT parameter-count contradiction in §6.125: the original full
owned and outside mark coordinates are independent ONCE, and every
group must pay the same fixed candidate form's own projective parameter
field. A nonzero candidate normalized by one actual coordinate saves
one parameter. This is only the final counting step: each group cost
and actual owned form parametrization must be proved separately. -/
theorem v24_original_one_same_independent_mark_array_cannot_contain_a_projectively_normalized_candidate_whose_genuine_groups_pay_its_owner_dimension_dec27
    {K E:Type}[Field K][Field E][Algebra K E]
    {B C k groups e N:ℕ}(size:Fin groups→ℕ)
    (z:V24LocalActualMarkLabelsDec27 B C k groups size→E)
    (ind:AlgebraicIndependent K z)
    (P:Finset E)(pcard:P.card+1≤N)
    (Q:Fin groups→Finset E)
    (pay : ∀ i,e+size i-1≤B+C)
    (charge : N≤∑ i,size i*(e+size i-1))
    (qcard : ∀ i,(Q i).card≤size i*(B+C)-size i*(e+size i-1))
    (qmem : ∀ (i:Fin groups)(j:Fin (size i))(v:Fin B⊕Fin C),
       z (.inr ⟨i,(j,v)⟩)∈IntermediateField.adjoin K
         (((Finset.univ.image (fun t:Fin k×(Fin B⊕Fin C)=>z (.inl t)))∪P∪Q i:Finset E):Set E)) :
    False := by
  classical
  let O:Finset E:=Finset.univ.image (fun t:Fin k×(Fin B⊕Fin C)=>z (.inl t))
  let Qall:Finset E:=Finset.univ.biUnion Q
  let R:=O∪P∪Qall
  have all (v:V24LocalActualMarkLabelsDec27 B C k groups size):z v∈IntermediateField.adjoin K (R:Set E):=by
    rcases v with j|⟨i,j,w⟩
    · exact IntermediateField.subset_adjoin K _
       (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)))
    · have incl : O∪P∪Q i ⊆ R:=by
        intro x hx
        rcases Finset.mem_union.mp hx with hp|hq
        · exact Finset.mem_union_left _ hp
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩)
      exact IntermediateField.adjoin.mono _ _ _ incl (qmem i j w)
  have bound:=v24_independent_table_of_literal_labels_requires_its_full_cardinality_in_one_generated_field_dec27 z ind R all
  have Ocard:O.card≤k*(B+C):=by
    simpa only [O,Finset.card_univ,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
      using (Finset.card_image_le (s:=Finset.univ) (f:=fun t:Fin k×(Fin B⊕Fin C)=>z (.inl t)))
  have Qcard:Qall.card≤∑ i:Fin groups,(Q i).card := Finset.card_biUnion_le
  have Rcard:R.card≤O.card+P.card+Qall.card:=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have sup:∑ i:Fin groups,(Q i).card≤
      ∑ i:Fin groups,size i*(B+C)-size i*(e+size i-1):=
    Finset.sum_le_sum (fun i _=>qcard i)
  have sumEq :
      (∑ i:Fin groups,size i*(B+C)-size i*(e+size i-1))+
       (∑ i:Fin groups,size i*(e+size i-1))=
       ∑ i:Fin groups,size i*(B+C) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>Nat.sub_add_cancel (Nat.mul_le_mul_left _ (pay i)))
  have cardLabels:Fintype.card (V24LocalActualMarkLabelsDec27 B C k groups size)=
     k*(B+C)+∑ i:Fin groups,size i*(B+C):=by
    simp only [V24LocalActualMarkLabelsDec27,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_sigma]
  rw [cardLabels] at bound
  omega

#print axioms v24_adjoin_over_the_actual_internal_coefficient_field_is_contained_in_one_global_parameter_union_dec27
#print axioms v24_independent_table_of_literal_labels_requires_its_full_cardinality_in_one_generated_field_dec27
#print axioms v24_original_one_same_independent_mark_array_cannot_contain_a_projectively_normalized_candidate_whose_genuine_groups_pay_its_owner_dimension_dec27
end
end RectangularH3.PaperPencil
