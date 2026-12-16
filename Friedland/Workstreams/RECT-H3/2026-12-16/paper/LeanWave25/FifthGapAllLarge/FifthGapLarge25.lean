import FifthFourPlan

namespace RectangularH3.OneSided.Many.Fifth.Four
open TailPlus (Wide Tail)
open Unary (Class Block axisOf kind idx_cover)
noncomputable section

theorem geometry {n : ℕ} (hn : 3≤n) :
    let b := 7*n+4
    GridSpan 4 b (b+7) (2*b+5) := by
  let i₀ : Fin n := ⟨0,by omega⟩
  let se := Fintype.equivFin (Option (P n))
  let s (j : Option (P n)) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P n → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective (P n))
  have hcard : Fintype.card (P n) = 7*n+4 := by
    simp [P,Wide,Tail,T,Lot,Bucket,Fintype.card_prod,Fintype.card_sum]
  have hwidth : 2≤Fintype.card (P n) := by rw [hcard];omega
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  let anchor : K → Labels (P n) 5 := fun k => .inl (.inl (k,i₀))
  have hanchor : Function.Injective anchor := fun _ _ e => congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj e))
  refine Weighted.grid_of_weighted (by decide : 0<5) hcard (g hn) batch weight axisOf idx_cover support
    anchor hanchor ?_ color hc s hs lam hl ?_ hw
  · intro k d
    by_cases e : d=k <;> simp [weight,anchor,tag,e]
  · intro k
    cases k with
    | none => exact Weighted.open_kills _ _ _ _ _ _ ⟨par hn,mixed_kills hn s hs lam hl⟩
    | some k => exact Weighted.open_kills _ _ _ _ _ _ (dep_kills hn k s hs lam hl)

theorem fourth_residue (b : ℕ) (hb : 19≤b) (hr : b%7=4) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  change GridSpan 4 b (b+5+2) (expected 4 b (b+5+2))
  have he : b=7*(b/7)+4 := by omega
  rw [(long_rank_iff b 5 (by omega)).mpr (by omega),he]
  exact geometry (by omega : 3≤b/7)

end
end RectangularH3.OneSided.Many.Fifth.Four

namespace RectangularH3.OneSided.Many.Fifth

theorem fifth_gap_large (b : ℕ) (hb : 19≤b) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  by_cases h : b%7=4
  · exact Four.fourth_residue b hb h
  · exact Five.Nineteen.fifth_except_four_all b hb h

#print axioms Four.geometry
#print axioms Four.fourth_residue
#print axioms fifth_gap_large
end RectangularH3.OneSided.Many.Fifth
