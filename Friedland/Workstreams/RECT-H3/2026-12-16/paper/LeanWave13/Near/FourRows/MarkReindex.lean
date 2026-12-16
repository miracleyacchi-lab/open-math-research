import MarkOpen

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {T P : Type*} [Fintype T] [DecidableEq T]

abbrev SharedVar (P : Type*) := (P × P) ⊕ Option P

/-- Row/column transport must leave the dependent spare row distinguished. -/
def markRename (e : Coord T ≃ P) : MarkVar T ≃ SharedVar P :=
  Equiv.sumCongr (Equiv.prodCongr e e) (Equiv.optionCongr e)

/-- A sufficient polynomial open pulls back along an equivalence of variables. -/
theorem generic_reindex {A B : Type*} (e : A ≃ B) (P : (A → ℂ) → Prop)
    (h : Contact.Generic P) : Contact.Generic (fun v => P (v ∘ e)) := by
  obtain ⟨f,hf,force⟩ := h
  refine ⟨rename e f,?_,?_⟩
  · intro he
    apply hf
    exact (rename_injective e e.injective) (by simpa using he)
  · intro v hv
    apply force
    simpa only [eval_rename] using hv

theorem shared_regular_marks (es : Fin 3 → Coord T ≃ P)
    (s : Option P → ℂ) (hs : Function.Injective s) (lam : P → ℂ)
    (hlam : Function.Injective lam) :
    Contact.Generic (fun v : SharedVar P → ℂ => ∀ k : Fin 3,
      Function.Injective
        (((markMatrix (s ∘ Equiv.optionCongr (es k)) (lam ∘ es k)).map
          (eval (v ∘ markRename (es k)))).mulVec)) := by
  apply Contact.generic_forall
  intro k
  refine generic_reindex (markRename (es k)) (fun x => Function.Injective
    (((markMatrix (s ∘ Equiv.optionCongr (es k)) (lam ∘ es k)).map (eval x)).mulVec)) ?_
  exact mark_zero_generic _ (hs.comp (Equiv.optionCongr (es k)).injective)
    _ (hlam.comp (es k).injective)

#print axioms shared_regular_marks
end
end RectangularH3.OneSided
