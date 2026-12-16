import RawAnchorFrames
import RectArbitrarySpare
import Mathlib.Logic.Equiv.Fintype
import HWitnessTransport

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

theorem h_any_parity_wave14 (b : ℕ) (hb : 2 ≤ b)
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

/-- The balanced allocation uses all 3(q+1) J labels, including the
literal spare. Each block may use a differently placed witness spare;
all resulting certificates are opened on the same original chart. -/
theorem b_mod_two_first_gap (q : ℕ) :
    GridSpan 4 (3*q+2) (3*q+2+3) (2*(3*q+2)+1) := by
  classical
  let b := 3*q+2
  let T := Fin (q+1)
  let U := Fin q
  let _ : Nonempty T := ⟨⟨0,by simp⟩⟩
  let m : (Fin 3 × T) ≃ Option (Fin b) := Fintype.equivOfCardEq (by
    simp [T,b,Fintype.card_prod,Fintype.card_option]
    omega)
  let e : RC T U ≃ Fin b := Fintype.equivOfCardEq (by
    simp [T,U,b,RC,Fintype.card_sum,Fintype.card_prod]
    omega)
  let recv (k : Fin 3) (i : T) := m (k,i)
  let mark : Option (Fin b) → Fin 3 := fun j => (m.symm j).1
  let se : Option (Fin b) ≃ Fin (b+1) := Fintype.equivFinOfCardEq (by simp)
  let s (j : Option (Fin b)) : ℂ := (se j).val
  let lam (p : Fin b) : ℂ := p.val
  have hs : Function.Injective s := fun _ _ h => se.injective (Fin.ext (Nat.cast_injective h))
  have hl : Function.Injective lam := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨color,hc,hw⟩ := h_any_parity_wave14 b (by omega) s hs
  refine four_first_gap_of_raw_marks recv mark ?_ color hc s hs lam hl ?_ hw
  · intro k i
    simp [mark,recv]
  · intro k
    let A (i : T) := e.optionCongr (some (.inl (0,i)))
    have hA : Function.Injective A := by
      intro i j h
      exact congrArg Prod.snd (Sum.inl.inj (Option.some.inj (e.optionCongr.injective h)))
    have hR : Function.Injective (recv k) := by
      intro i j h
      exact congrArg Prod.snd (m.injective h)
    obtain ⟨E,hE⟩ := Equiv.Perm.exists_extending_pair A (recv k) hA hR
    have hcard : Fintype.card U ≤ Fintype.card T := by simp [U,T]
    have h := rect_perm_open e (e.optionCongr.trans E) s hs lam hl hcard
    convert h using 2
    funext i
    exact (hE i).symm

#print axioms b_mod_two_first_gap
end
end RectangularH3.OneSided
