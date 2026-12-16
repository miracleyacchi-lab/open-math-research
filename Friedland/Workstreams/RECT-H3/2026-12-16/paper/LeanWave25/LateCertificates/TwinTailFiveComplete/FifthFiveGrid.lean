import FifthFive
import TopClosure25

namespace RectangularH3.OneSided.Many.Fifth.Five
open TailPlus (Wide Tail)
noncomputable section

theorem slices {n : ℕ} (hn : 0<n) (grp : P n → Fin 5)
    (route : ∀ k : Bucket 5, TailActual.Route k grp tag ⊕ TwinTail.Route k grp tag) :
    let b := 7*n+5
    GridSpan 4 b (b+7) (2*b+5) := by
  let se := Fintype.equivFin (Option (P n))
  let s (j : Option (P n)) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P n → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective (P n))
  have hb : Fintype.card (P n)=7*n+5 := by
    simp [P,Wide,Tail,T,Lot,Bucket,Fintype.card_prod,Fintype.card_sum]
  have hwidth : 2≤Fintype.card (P n) := by rw [hb];omega
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  refine grid_of_slots (by decide : 0<5) hb grp tag ?_ color hc s hs lam hl ?_ hw
  · intro k
    exact ⟨.inl (.inl (k,⟨0,hn⟩)),rfl⟩
  · intro k
    rcases route k with t|t
    · exact slot_open _ _ _ _ _ ⟨TailActual.param t,
        TailActual.slot_clear t (fun _ => rfl) s hs lam hl⟩
    · exact slot_open _ _ _ _ _ ⟨TwinTail.param t,
        TwinTail.slot_clear t (fun _ => rfl) s hs lam hl⟩

theorem fifth_five_large (b : ℕ) (hb : 20≤b) (hr : b%7=5) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  change GridSpan 4 b (b+5+2) (expected 4 b (b+5+2))
  have he : b=7*(b/7)+5 := by omega
  rw [(long_rank_iff b 5 (by omega)).mpr (by omega),he]
  exact slices (by omega : 0<b/7) g (routes (by omega))

theorem fifth_except_four (b : ℕ) (hb : 20≤b) (hr : b%7≠4) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  by_cases h : b%7=5
  · exact fifth_five_large b hb h
  · exact fifth_gap_except_four_five b (by omega) hr h

#print axioms slices
#print axioms fifth_five_large
#print axioms fifth_except_four
end
end RectangularH3.OneSided.Many.Fifth.Five
