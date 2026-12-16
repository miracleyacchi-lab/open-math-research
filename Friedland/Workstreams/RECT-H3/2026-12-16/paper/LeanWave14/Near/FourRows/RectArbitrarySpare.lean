import MarkRows

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {P T U : Type*} [Fintype P] [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

def rectPermuteParam (e : RC T U ≃ P) (E : Option (RC T U) ≃ Option P) :
    SharedVar P → ℂ :=
  Sum.elim (fun (j,p) => rectRel (E.symm (some j)) (e.symm p)) (fun j => rectVoice (E.symm j))

private theorem rect_sumRel (p : RC T U) : ∑ j, rectRel j p = 0 := by
  rw [Fintype.sum_option]
  simp [rectRel]

theorem rect_perm_rel (e : RC T U ≃ P) (E : Option (RC T U) ≃ Option P)
    (j : Option P) (p : P) :
    sharedRel (rectPermuteParam e E) j p = rectRel (E.symm j) (e.symm p) := by
  cases j with
  | some j => rfl
  | none =>
    have h := E.symm.sum_comp (fun j => rectRel j (e.symm p))
    rw [rect_sumRel, Fintype.sum_option] at h
    change -(∑ j, rectRel (E.symm (some j)) (e.symm p)) = rectRel (E.symm none) (e.symm p)
    exact (eq_neg_of_add_eq_zero_left h).symm

theorem rect_perm_witness (e : RC T U ≃ P) (E : Option (RC T U) ≃ Option P)
    (s : Option P → ℂ) (hs : Function.Injective s) (lam : P → ℂ)
    (hlam : Function.Injective lam) (hcard : Fintype.card U ≤ Fintype.card T) :
    MarkBlock (fun i : T => E (some (.inl (0,i)))) s lam (rectPermuteParam e E) := by
  intro f h0 h1 h2
  have hv : f ∘ e=0 := by
    apply rectangular_mark_kernel (s ∘ E) (hs.comp E.injective) (lam ∘ e) _
      (hlam.comp e.injective) hcard
    · intro i
      have H := h0 i
      simp only [markFirst,sharedDot,rect_perm_rel,Equiv.symm_apply_apply] at H
      rw [← e.sum_comp (fun p => rectRel (some (.inl (0,i))) (e.symm p) * f p)] at H
      simpa [rdot,rectRel] using H
    · intro i
      have H := h1 i
      simp only [markSecond,sharedDot,rect_perm_rel,Equiv.symm_apply_apply] at H
      rw [← e.sum_comp (fun p => lam p * rectRel (some (.inl (0,i))) (e.symm p) * f p)] at H
      simpa [rdot,rectRel] using H
    · intro i
      have H := h2 i
      simp only [markThird,sharedDot,rect_perm_rel] at H
      rw [← E.sum_comp (fun k => (sharedV (rectPermuteParam e E) k -
        sharedV (rectPermuteParam e E) (E (some (.inl (0,i))))) /
        (s k - s (E (some (.inl (0,i))))) *
        ∑ p, rectRel (E.symm k) (e.symm p) * f p)] at H
      simp only [sharedV,rectPermuteParam,Sum.elim_inr,Equiv.symm_apply_apply] at H
      simp_rw [← e.sum_comp (fun p => rectRel _ (e.symm p) * f p),
        Equiv.symm_apply_apply] at H
      exact H
  funext p
  obtain ⟨j,rfl⟩ := e.surjective p
  exact congrFun hv j

theorem rect_perm_open (e : RC T U ≃ P) (E : Option (RC T U) ≃ Option P)
    (s : Option P → ℂ) (hs : Function.Injective s) (lam : P → ℂ)
    (hlam : Function.Injective lam) (hcard : Fintype.card U ≤ Fintype.card T) :
    Contact.Generic (MarkBlock (fun i : T => E (some (.inl (0,i)))) s lam) :=
  mark_block_open _ _ _ ⟨_,rect_perm_witness e E s hs lam hlam hcard⟩

#print axioms rect_perm_open
end
end RectangularH3.OneSided
