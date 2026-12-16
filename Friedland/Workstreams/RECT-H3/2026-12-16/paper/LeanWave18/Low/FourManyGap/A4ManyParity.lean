import A4ManyH
import HWitnessTransport

namespace RectangularH3.OneSided.Many
open scoped BigOperators
noncomputable section

theorem h_any_parity {P : Type*} [Fintype P] (hb : 2 ≤ Fintype.card P)
    (s : Option P → ℂ) (hs : Function.Injective s) :
    ∃ color : P → Fin 2, Function.Surjective color ∧ ∃ v, HKills color s v := by
  classical
  let n := Fintype.card P/2
  have hn : 0<n := by omega
  let n0 : Fin n := ⟨0,hn⟩
  by_cases h : Fintype.card P%2=0
  · let Q := Fin 2 × Fin n
    let eq : P ≃ Q := Fintype.equivOfCardEq (by simp [Q,Fintype.card_prod]; omega)
    let s' := s ∘ eq.symm.optionCongr
    have hs' := hs.comp eq.symm.optionCongr.injective
    refine ⟨Prod.fst ∘ eq, ?_, _, h_witness_reindex eq Prod.fst s evenHParam (even_h_witness s' hs')⟩
    intro d
    exact ⟨eq.symm (d,n0),by simp⟩
  · let Q := Option (Fin 2 × Fin n)
    let eq : P ≃ Q := Fintype.equivOfCardEq (by simp [Q,Fintype.card_prod,Fintype.card_option]; omega)
    let s' := s ∘ eq.symm.optionCongr
    have hs' := hs.comp eq.symm.optionCongr.injective
    refine ⟨oddColor ∘ eq, ?_, _, h_witness_reindex eq oddColor s oddHParam (odd_h_witness s' hs')⟩
    intro d
    exact ⟨eq.symm (some (d,n0)),by simp [oddColor]⟩

#print axioms h_any_parity
end
end RectangularH3.OneSided.Many
