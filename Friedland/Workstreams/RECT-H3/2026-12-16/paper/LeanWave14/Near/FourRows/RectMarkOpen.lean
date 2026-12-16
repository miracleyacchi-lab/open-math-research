import MarkRows

namespace RectangularH3.OneSided
open scoped Matrix BigOperators
noncomputable section
variable {P Q T U : Type*} [Fintype P] [Fintype Q] [Fintype T] [Fintype U]

theorem sharedRel_eq (e : P ≃ Q) (w : SharedVar Q → ℂ) (j : Option P) (p : P) :
    sharedRel (w ∘ sharedRename e) j p = sharedRel w (e.optionCongr j) (e p) := by
  cases j with
  | some j => rfl
  | none =>
    change -(∑ k, sharedY w (e k) (e p)) = -(∑ k, sharedY w k (e p))
    exact congrArg Neg.neg (e.sum_comp (fun k => sharedY w k (e p)))

theorem first_reindex (e : P ≃ Q) (w : SharedVar Q → ℂ) (j : Option P) (f : Q → ℂ) :
    markFirst (w ∘ sharedRename e) j (f ∘ e) = markFirst w (e.optionCongr j) f := by
  simp only [markFirst,sharedDot,sharedRel_eq,Function.comp_apply]
  exact e.sum_comp (fun p => sharedRel w (e.optionCongr j) p * f p)

theorem second_reindex (e : P ≃ Q) (w : SharedVar Q → ℂ) (lam f : Q → ℂ) (j : Option P) :
    markSecond (w ∘ sharedRename e) (lam ∘ e) j (f ∘ e) =
      markSecond w lam (e.optionCongr j) f := by
  simp only [markSecond,sharedDot,sharedRel_eq,Function.comp_apply]
  exact e.sum_comp (fun p => lam p * sharedRel w (e.optionCongr j) p * f p)

theorem third_reindex (e : P ≃ Q) (w : SharedVar Q → ℂ) (s : Option Q → ℂ)
    (j : Option P) (f : Q → ℂ) :
    markThird (w ∘ sharedRename e) (s ∘ e.optionCongr) j (f ∘ e) =
      markThird w s (e.optionCongr j) f := by
  change (∑ k, _ * markFirst (w ∘ sharedRename e) k (f ∘ e)) = _
  simp only [first_reindex]
  exact e.optionCongr.sum_comp (fun k =>
    (sharedV w k - sharedV w (e.optionCongr j)) /
      (s k - s (e.optionCongr j)) * markFirst w k f)

omit [Fintype T] in
theorem mark_reindex (e : P ≃ Q) (recv : T → Option P)
    (w : SharedVar Q → ℂ) (s : Option Q → ℂ) (lam : Q → ℂ)
    (hw : MarkBlock recv (s ∘ e.optionCongr) (lam ∘ e) (w ∘ sharedRename e)) :
    MarkBlock (e.optionCongr ∘ recv) s lam w := by
  intro f h0 h1 h2
  have h : f ∘ e = 0 := hw (f ∘ e)
    (fun i => (first_reindex e w (recv i) f).trans (h0 i))
    (fun i => (second_reindex e w lam f (recv i)).trans (h1 i))
    (fun i => (third_reindex e w s (recv i) f).trans (h2 i))
  funext p
  obtain ⟨i,rfl⟩ := e.surjective p
  exact congrFun h i

section
variable [DecidableEq T] [DecidableEq U]

def rectParam : SharedVar (RC T U) → ℂ :=
  Sum.elim (fun (j,p) => rectY j p) rectVoice

theorem rect_mark_witness (s : Option (RC T U) → ℂ) (hs : Function.Injective s)
    (lam : RC T U → ℂ) (hlam : Function.Injective lam)
    (hcard : Fintype.card U ≤ Fintype.card T) :
    MarkBlock (fun i : T => some (.inl (0,i))) s lam rectParam := by
  intro f h0 h1 h2
  exact rectangular_mark_kernel s hs lam f hlam hcard h0 h1 h2

theorem rect_mark_open (e : RC T U ≃ P) (s : Option P → ℂ)
    (hs : Function.Injective s) (lam : P → ℂ) (hlam : Function.Injective lam)
    (hcard : Fintype.card U ≤ Fintype.card T) :
    Contact.Generic (MarkBlock (fun i : T => some (e (.inl (0,i)))) s lam) := by
  have hg := mark_block_open _ _ _ ⟨_,rect_mark_witness (s ∘ e.optionCongr)
    (hs.comp e.optionCongr.injective) (lam ∘ e) (hlam.comp e.injective) hcard⟩
  apply (generic_reindex (sharedRename e) _ hg).mono
  intro v hv
  exact mark_reindex e _ v s lam hv

#print axioms rect_mark_open
end
end
end RectangularH3.OneSided
