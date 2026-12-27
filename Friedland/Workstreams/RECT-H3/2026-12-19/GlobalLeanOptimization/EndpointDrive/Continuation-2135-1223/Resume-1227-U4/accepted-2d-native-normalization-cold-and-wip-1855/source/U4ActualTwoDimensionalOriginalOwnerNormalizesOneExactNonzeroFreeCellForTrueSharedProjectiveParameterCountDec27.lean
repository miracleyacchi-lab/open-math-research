import U4V24OriginalTwoDimensionalInternalBlockHasExactlyTheNativeGroupCellParameterUpperBoundDec27R2
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
namespace RectangularH3.PaperPencil.V24TwoInternalDec27
open IntermediateField
open scoped BigOperators
noncomputable section

/-- The actual local form lies in an extension field. Normalize one of
its own nonzero free cells. Every original coefficient is then generated
by the other true free cells over the internal-owner coefficient field.
This is the exact projective N−1 parameter statement for §6.125–126. -/
theorem actual_two_dimensional_owner_form_has_a_nonzero_free_cell_and_normalized_native_free_minus_one_parameters_dec27
  {K E:Type}[Field K][Field E][Algebra K E][CharZero E]
  {g:ℕ}{sz:Fin g→ℕ}{m n:ℕ}
  (F:Tensor E g sz m n)(hF:OwnerConditions F)(nz:F≠0):
  ∃ α:E,α≠0 ∧ ∃ P:Finset E,
    P.card+1≤Fintype.card (Free g sz m n) ∧
    OwnerConditions (fun i j k=>F i j k/α) ∧
    ∀ q:Free g sz m n,readFree (fun i j k=>F i j k/α) q∈IntermediateField.adjoin K (P:Set E) := by
  classical
  obtain ⟨p,hp⟩:∃ p:Free g sz m n,readFree F p≠0:=by
    by_contra! no
    apply nz
    apply true_owner_cell_read_injective_dec27 F hF
    funext p;exact no p
  let α:=readFree F p
  let H : Tensor E g sz m n:=fun i j k=>F i j k/α
  have readH (q:Free g sz m n):readFree H q=readFree F q/α:=by
    rcases q with ⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|⟨i,q⟩ <;> rfl
  have ok:OwnerConditions H:=by
    refine ⟨?_,?_,?_⟩
    · intro q i
      change F i (.inl q) (.inl q)/α=0
      rw [hF.1 q i,zero_div]
    · intro q j
      have h:=congrArg (fun d:E=>d/α) (hF.2.1 q j)
      change F 0 (.inl q) j/α+(q.1.val:E)*(F 1 (.inl q) j/α)=0
      simpa only [add_div,mul_div_assoc,zero_div] using h
    · intro q i
      have h:=congrArg (fun d:E=>d/α) (hF.2.2 q i)
      change F 0 i (.inl q)/α+(q.1.val:E)*(F 1 i (.inl q)/α)=0
      simpa only [add_div,mul_div_assoc,zero_div] using h
  let P : Finset E := (Finset.univ.erase p).image (readFree H)
  let S := IntermediateField.adjoin K (P:Set E)
  have pmem (q:Free g sz m n):readFree H q∈S:=by
    by_cases same:q=p
    · rw [same,readH,div_self hp]
      exact S.one_mem
    · exact IntermediateField.subset_adjoin K _ <|
      Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩,rfl⟩
  have card : P.card+1≤Fintype.card (Free g sz m n):=by
    have h:=Finset.card_image_le (s:=Finset.univ.erase p) (f:=readFree H)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at h
    have pos:0<Fintype.card (Free g sz m n):=Fintype.card_pos_iff.mpr ⟨p⟩
    change P.card≤Fintype.card (Free g sz m n)-1 at h
    omega
  exact ⟨α,hp,P,card,ok,pmem⟩

#print axioms actual_two_dimensional_owner_form_has_a_nonzero_free_cell_and_normalized_native_free_minus_one_parameters_dec27
end
end RectangularH3.PaperPencil.V24TwoInternalDec27
