import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic

namespace RectangularH3.Transportation

/-- Exact transportation of unit copies with one forbidden
row/column pair. Label sets S,T are the copies of the forbidden row
and of the forbidden column. Once S fits in Tᶜ, all remaining copies
are matched by an arbitrary bijection; no graph search is needed. -/
theorem one_forbidden_bijection {X Y : Type*} [Fintype X] [Fintype Y]
    (S : Set X) (T : Set Y) [Fintype S] [Fintype T]
    (hXY : Fintype.card X=Fintype.card Y)
    (h : Fintype.card S+Fintype.card T≤Fintype.card X) :
    ∃ f : X ≃ Y, ∀ x∈S, f x ∉ T := by
  classical
  have hST : Fintype.card S≤Fintype.card (Tᶜ : Set Y) := by
    rw [Fintype.card_compl_set]
    omega
  obtain ⟨e⟩ : Nonempty (S ↪ (Tᶜ : Set Y)) :=
    Function.Embedding.nonempty_of_card_le hST
  let E : S ↪ Y := e.trans (Function.Embedding.subtype (· ∈ (Tᶜ : Set Y)))
  let U := Set.range E
  let eu : S ≃ U := Equiv.ofInjective E E.injective
  have hE : Fintype.card S = Fintype.card U := Fintype.card_congr eu
  let ec : (Sᶜ : Set X) ≃ (Uᶜ : Set Y) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,hXY,hE])
  let f := (Equiv.Set.sumCompl S).symm.trans ((eu.sumCongr ec).trans (Equiv.Set.sumCompl U))
  refine ⟨f,fun x hx => ?_⟩
  have hxe : f x = E ⟨x,hx⟩ := by
    change (Equiv.Set.sumCompl U) ((eu.sumCongr ec) ((Equiv.Set.sumCompl S).symm x)) = _
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hx]
    rfl
  rw [hxe]
  exact (e ⟨x,hx⟩).property

#print axioms one_forbidden_bijection
end RectangularH3.Transportation
