import ProjectiveCompletion
/-! Fill the actual raw chart slots. This uses the earlier completion lemma
once, for owners, selected marks and (by transposition) quotient rows. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H J X O D Z : Type*} [Field K] [Fintype H] [Fintype J] [Fintype X]
    [Fintype O] [Fintype D] [Fintype Z] [DecidableEq X] [DecidableEq J]

theorem extend_slots (e : O ↪ X) (A : Matrix X O K)
    (hA : Function.Injective A.mulVec) :
    ∃ B M : Matrix X X K, B * M = 1 ∧ ∀ i o, B i (e o) = A i o := by
  classical
  let E := (Equiv.sumComm O (Retained e)).trans (splitChart e)
  have hc : Fintype.card O + Fintype.card (Retained e) = Fintype.card X := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr E
  obtain ⟨c⟩ := complete_owners A hA hc
  refine ⟨c.forward.submatrix id E.symm,c.backward.submatrix E.symm id,?_,?_⟩
  · rw [submatrix_mul_equiv,c.right,submatrix_id_id]
  · intro i o
    change c.forward i (E.symm (E (.inl o))) = _
    rw [Equiv.symm_apply_apply,c.owner]

theorem receiving_slots (e : O ⊕ D ≃ X) (F : Matrix D X K)
    (hf : Function.Surjective F.mulVec) :
    ∃ B M : Matrix X X K, B * M = 1 ∧ ∀ d z, M (e (.inr d)) z = F d z := by
  let ed : D ↪ X := ⟨fun d => e (.inr d),fun _ _ h => Sum.inr.inj (e.injective h)⟩
  have hFt := (Contact.mulVec_injective_iff_transpose_surjective Fᵀ).mpr
    (by rw [transpose_transpose]; exact hf)
  obtain ⟨B,M,h,hrow⟩ := extend_slots ed Fᵀ hFt
  refine ⟨Mᵀ,Bᵀ,?_,fun d z => hrow z d⟩
  rw [← transpose_mul,h,transpose_one]

theorem owner_slots (e : O ⊕ D ≃ X) (g : Z ≃ X) (x : O → Z → K)
    (hx : Function.Surjective (of x).mulVec) :
    ∃ B M : Matrix X X K, B * M = 1 ∧ ∀ o z, B (g z) (e (.inl o)) = x o z := by
  let eo : O ↪ X := ⟨fun o => e (.inl o),fun _ _ h => Sum.inl.inj (e.injective h)⟩
  let A := (of x)ᵀ.submatrix g.symm id
  have ht := (Contact.mulVec_injective_iff_transpose_surjective (of x)ᵀ).mpr
    (by rw [transpose_transpose]; exact hx)
  have ha : Function.Injective A.mulVec := by
    intro v w he
    apply ht
    funext z
    have hh := congrFun he (g z)
    simpa [A,Matrix.mulVec_apply_eq_sum] using hh
  obtain ⟨B,M,h,hrow⟩ := extend_slots eo A ha
  refine ⟨B,M,h,fun o z => ?_⟩
  have hh := hrow (g z) o
  change B (g z) (e (.inl o)) = x o (g.symm (g z)) at hh
  rwa [Equiv.symm_apply_apply] at hh

theorem marked_slots (es : Option H ↪ Option J) (w : J → H → K)
    (hw : FullEval w) (e : H ↪ J) :
    ∃ Y : Matrix (Option J) (Option J) K,
      Y.det ≠ 0 ∧ ∀ h j, Y j (es h) = selected w h j := by
  let A : Matrix (Option J) (Option H) K := of fun j h => selected w h j
  have ha : Function.Injective A.mulVec := by
    intro v t ht
    have hz : (fun h => v (some h)) = (fun h => t (some h)) := by
      apply eval_injective hw e
      funext j
      simpa [A,Matrix.mulVec_apply_eq_sum,Fintype.sum_option,selected] using
        congrFun ht (some j)
    funext i
    cases i with
    | none =>
      simpa [A,Matrix.mulVec_apply_eq_sum,Fintype.sum_option,selected] using
        congrFun ht none
    | some h => exact congrFun hz h
  obtain ⟨Y,M,hY,h⟩ := extend_slots es A ha
  refine ⟨Y,?_,fun i j => h j i⟩
  have hd := congrArg Matrix.det hY
  rw [det_mul,det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

#print axioms extend_slots
#print axioms receiving_slots
#print axioms owner_slots
#print axioms marked_slots
end
end RectangularH3.Projective
