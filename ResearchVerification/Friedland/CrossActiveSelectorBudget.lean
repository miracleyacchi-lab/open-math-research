import Mathlib

namespace ResearchVerification

/-- Active selectors reserve every one of their q copies; complement selectors
must inject into the remaining copies. This is a cardinality lemma only. -/
theorem crossActiveSelectorBudget {Z : Type*} [Fintype Z] (A B q : ℕ)
    (active : Fin A → Z) (comp : Fin B → Z × Fin q)
    (ha : Function.Injective active) (hc : Function.Injective comp)
    (hd : ∀ i j, active i ≠ (comp j).1) :
    A * q + B ≤ Fintype.card Z * q := by
  let f : (Fin A × Fin q) ⊕ Fin B → Z × Fin q
    | Sum.inl x => (active x.1, x.2)
    | Sum.inr y => comp y
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have h' : (active x.1, x.2) = (active y.1, y.2) := h
        have h₁ : active x.1 = active y.1 :=
          congrArg (fun z : Z × Fin q => z.1) h'
        have h₂ : x.2 = y.2 := congrArg (fun z : Z × Fin q => z.2) h'
        exact congrArg Sum.inl (Prod.ext (ha h₁) h₂)
      | inr y => exact False.elim (hd x.1 y (congrArg Prod.fst h))
    | inr x =>
      cases y with
      | inl y => exact False.elim (hd y.1 x (congrArg Prod.fst h).symm)
      | inr y => exact congrArg Sum.inr (hc h)
  simpa using Fintype.card_le_of_injective f hf

end ResearchVerification

#print axioms ResearchVerification.crossActiveSelectorBudget
