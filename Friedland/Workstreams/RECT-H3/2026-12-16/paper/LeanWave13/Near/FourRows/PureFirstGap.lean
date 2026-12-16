import AnchorFrames
import HWitnessTransport

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

private theorem h_any_parity (b : ℕ) (hb : 2 ≤ b)
    (s : Option (Fin b) → ℂ) (hs : Function.Injective s) :
    ∃ color : Fin b → Fin 2, Function.Surjective color ∧ ∃ v, HKills color s v := by
  classical
  let n := b/2
  have hn : 0<n := by omega
  let n0 : Fin n := ⟨0,hn⟩
  by_cases h : b%2=0
  · let Q := Fin 2 × Fin n
    let eq : Fin b ≃ Q := Fintype.equivOfCardEq (by simp [Q,Fintype.card_prod]; omega)
    let s' := s ∘ eq.symm.optionCongr
    have hs' := hs.comp eq.symm.optionCongr.injective
    refine ⟨Prod.fst ∘ eq, ?_, _, h_witness_reindex eq Prod.fst s evenHParam (even_h_witness s' hs')⟩
    intro d
    exact ⟨eq.symm (d,n0),by simp⟩
  · let Q := Option (Fin 2 × Fin n)
    let eq : Fin b ≃ Q := Fintype.equivOfCardEq (by simp [Q,Fintype.card_prod,Fintype.card_option]; omega)
    let s' := s ∘ eq.symm.optionCongr
    have hs' := hs.comp eq.symm.optionCongr.injective
    refine ⟨oddColor ∘ eq, ?_, _, h_witness_reindex eq oddColor s oddHParam (odd_h_witness s' hs')⟩
    intro d
    exact ⟨eq.symm (some (d,n0)),by simp [oddColor]⟩

theorem b_multiple_three_first_gap (q : ℕ) (hq : 0<q) :
    GridSpan 4 (3*q) (3*q+3) (2*(3*q)+1) := by
  classical
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let m : Coord (Fin q) ≃ Fin (3*q) := Fintype.equivOfCardEq (by simp [Coord,Fintype.card_prod])
  let es (k : Fin 3) := (Equiv.prodCongr (Equiv.swap 0 k) (Equiv.refl (Fin q))).trans m
  let mark : Option (Fin (3*q)) → Fin 3 := fun j => j.elim 0 (fun p => (m.symm p).1)
  let se : Option (Fin (3*q)) ≃ Fin (3*q+1) := Fintype.equivFinOfCardEq (by simp)
  let s (j : Option (Fin (3*q))) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ h => se.injective (Fin.ext (Nat.cast_injective h))
  obtain ⟨color,hc,hw⟩ := h_any_parity (3*q) (by omega) s hs
  apply four_first_gap_of_marks es mark _ color hc s hs hw
  intro k i
  simp [mark,es]

#print axioms b_multiple_three_first_gap
end
end RectangularH3.OneSided
