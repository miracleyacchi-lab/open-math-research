import BoxATags1225
import MidSpareCritical

namespace RectangularH3.Backwards107

/-- Actual numerical input of the already verified Spare/6.36 endpoint.
No new geometry, Scope, or upper-rank assumption is introduced. -/
theorem spare_slice_of_exact_divisor1302 {a b c r : ℕ}
    (ha : 0<a) (hb : 2≤b+c) (h : a∣r)
    (hceil : a*b*c≤(a+b+c-2)*r) :
    Packet.Multi.Spare.Slice a b c r := by
  have hdiv : a*(r/a)=r := Nat.mul_div_cancel' h
  have hD : a+L b c=a+b+c-2 := by unfold L; omega
  change b*c≤r+(r/a)*L b c
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a*(b*c)=a*b*c := by ring
    _≤(a+b+c-2)*r := hceil
    _=(a+L b c)*r := by rw [hD]
    _=a*r+r*L b c := by ring
    _=a*r+(a*(r/a))*L b c := by rw [hdiv]
    _=a*(r+(r/a)*L b c) := by ring

theorem grid_rank_top_whole_divisor1302 {a b r : ℕ} (ha : 4≤a) (hab : a≤b)
    (hr : BoxAEligible1225 a b r) (hD : a∣r ∨ b∣r) :
    GridSpan a b (smallRankHigh0225 a b r) r := by
  let c := smallRankHigh0225 a b r
  obtain ⟨hs,he⟩ := direct_rank_top_window0711 ha hab hr.1 hr.2.1 hr.2.2.2.1
  have hs' : Strict a b c := hs
  have he' : expected a b c=r := he
  obtain ⟨_,_,hceil,_⟩ := Packet.Multi.Spare.ceiling_bounds hs'
  rw [he'] at hceil
  have hgrid : GridSpan a b c (expected a b c) := by
    apply Packet.Multi.Spare.grid_slice hs'
    rw [he']
    rcases hD with hD|hD
    · exact Or.inl (spare_slice_of_exact_divisor1302 (by omega) (by have := hs'.ordered₂; omega) hD hceil)
    · apply Or.inr
      apply spare_slice_of_exact_divisor1302 (by omega) (by have := hs'.ordered₂; omega) hD
      simpa only [Nat.add_comm b a,Nat.mul_comm b a] using hceil
  rwa [he'] at hgrid

/-- Exact remaining A-D geometry: the even-half-divisor case only.
The full-divisor branch is discharged by the original verified Spare
geometry before the old A classifier is consumed. -/
theorem direct_first_rank_box_half_divisor1302 (P : Scope) (code : ℕ→ℕ→ℕ)
    (hcheck : ∀ a b, 13≤a → a≤24 → a≤b → b≤64 →
      boxAWidthCheck1225 a b (code a b)=true)
    (hHalf : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) → (a∣2*r ∨ b∣2*r) →
      ¬a∣r → ¬b∣r → GridSpan a b (smallRankHigh0225 a b r) r)
    (hP : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) → 4*(a*b-r-L a b)≤5*L a b →
      GridSpan a b (smallRankHigh0225 a b r) r)
    (hU : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) → 2*L a b≤smallRankHigh0225 a b r+5 →
      GridSpan a b (smallRankHigh0225 a b r) r)
    (hOther : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) →
      4≤boxATagAt1225 (code a b) r → boxATagAt1225 (code a b) r≤9 →
      GridSpan a b (smallRankHigh0225 a b r) r) :
    DirectFirstRankBoxInputs1225 P := by
  apply direct_first_rank_box_of_tags1225 P code hcheck _ hP hU hOther
  intro a b r ha hA hab hb hr hp hd
  by_cases hf : a∣r ∨ b∣r
  · exact grid_rank_top_whole_divisor1302 (by omega) hab hr hf
  · exact hHalf a b r ha hA hab hb hr hp hd (fun h => hf (.inl h)) (fun h => hf (.inr h))

#print axioms spare_slice_of_exact_divisor1302
#print axioms grid_rank_top_whole_divisor1302
#print axioms direct_first_rank_box_half_divisor1302
end RectangularH3.Backwards107
