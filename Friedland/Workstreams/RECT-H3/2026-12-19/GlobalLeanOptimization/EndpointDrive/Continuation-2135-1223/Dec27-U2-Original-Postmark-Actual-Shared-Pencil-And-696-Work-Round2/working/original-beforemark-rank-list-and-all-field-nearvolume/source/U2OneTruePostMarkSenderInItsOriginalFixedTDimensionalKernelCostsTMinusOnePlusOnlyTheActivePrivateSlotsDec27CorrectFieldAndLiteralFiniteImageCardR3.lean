import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.BigOperators.Field
namespace RectangularH3.Gale
open IntermediateField
noncomputable section

/-- §6.117 uses precisely the genuine t-dimensional sender kernel at the original marks.
Normalize the sender and every auxiliary v on all private rows by a *single* nonzero
coordinate of that sender. The field of the normalized M and v costs t−1 plus only
those private slot coordinates actually permitted to be nonzero, not an m-by-E matrix. -/
theorem u2_one_sender_in_its_actual_fixed_kernel_chart_and_all_its_genuine_private_slots_are_over_at_most_t_minus_one_plus_the_active_slot_count_dec27
    {K L:Type}[Field K][Field L][Algebra K L]{t:ℕ}{I H:Type}[Fintype H]
    (basisData:Fin t→I→K)(x:Fin t→L)(nz:x≠0)(v:H→L)(active:Finset H)
    (support:∀h, h∉active→v h=0):
    ∃α:L,α≠0 ∧ ∃S:Finset L,S.card+1≤t+active.card ∧
      (∀i,(∑ j, x j * (algebraMap K L (basisData j i)))/α∈adjoin K (S:Set L)) ∧
      ∀h,v h/α∈adjoin K (S:Set L):=by
  classical
  obtain ⟨j,hj⟩:∃j,x j≠0:=by by_contra! hh;exact nz (funext hh)
  let α:=x j
  let expr i:=x i/α
  let J:Finset (Fin t):=Finset.univ.erase j
  let A:=J.image expr
  let B:=active.image (fun h=>v h/α)
  let S:=A∪B
  let F:=adjoin K (S:Set L)
  have countA:A.card+1≤t:=by
    have u:A.card≤J.card:=Finset.card_image_le
    have small:J.card+1=t:=by
      have hj0:=j.isLt
      simp only [J,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
      omega
    omega
  have countB:B.card≤active.card:=Finset.card_image_le
  have xs(i:Fin t):expr i∈F:=by
    by_cases h:i=j
    · subst i;change x j/x j ∈ F;simp [hj]
    · apply IntermediateField.subset_adjoin K _
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩)
  refine ⟨α,hj,S,?_,?_,?_⟩
  · have u:S.card≤A.card+B.card:=Finset.card_union_le _ _
    omega
  · intro i
    rw [Finset.sum_div]
    apply F.sum_mem
    intro j _
    rw [mul_div_right_comm]
    exact F.mul_mem (xs j) (F.algebraMap_mem _)
  · intro h
    by_cases hh:h∈active
    · exact IntermediateField.subset_adjoin K _ <| Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h,hh,rfl⟩)
    · rw [support h hh,zero_div];exact F.zero_mem
end
end RectangularH3.Gale
