import EarlyActiveGate0338
import EvenTwoValid0143
import SmallDeficitSpareAxes0338

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

/-- Minimal exceptional even members are assigned their actual old active
gate witnesses, rather than constructing a new finite geometry certificate. -/
theorem four_shift_two_active_10_0812 :
    ActivePermutationGate0338 4 10 14 22 := by
  refine ⟨(![6,5,6,5] : Fin 4→ℕ), ⟨![2,3,0,1],![2,3,0,1],by decide,by decide⟩,?_⟩
  decide +kernel

theorem four_shift_two_active_12_0812 :
    ActivePermutationGate0338 4 12 16 26 := by
  refine ⟨(![7,6,7,6] : Fin 4→ℕ), ⟨![3,0,1,2],![1,2,3,0],by decide,by decide⟩,?_⟩
  decide +kernel

/-- For the entire a=4, d=r-2b=2, b≥8 rank-top family, at least one
already accepted ancestor construction applies.  There is no new cut. -/
theorem four_shift_two_old_hits0812 {b c : ℕ} (hs : Strict 4 b c)
    (hb : 8≤b) (hc : c=b+4) (hr : expected 4 b c=2*b+2) :
    allPencilSpareHit0243 4 b c ∨
      evenOwnerTwoAltHit0143 4 b c ∨ activePermutationHit0338 4 b c := by
  by_cases ho : b%2=1
  · apply Or.inl
    apply spare_hit_zero_rank_mod0338 hs
    exact Or.inl (by rw [hr]; omega)
  · let m := b/2
    have hm : 4≤m := by dsimp [m]; omega
    have hbm : b=2*m := by dsimp [m]; omega
    by_cases hwide : 7≤m
    · right; left
      exact ⟨2,m,by decide,hwide,rfl,hbm,by omega,by omega⟩
    · have hcases : m=4 ∨ m=5 ∨ m=6 := by omega
      rcases hcases with h4 | h5 | h6
      · have hb8 : b=8 := by omega
        have hc12 : c=12 := by omega
        rw [hb8,hc12]
        left; left; left
        unfold ShortPencil.Wide.Gate ShortPencil.Wide.slots
        decide +kernel
      · have hb10 : b=10 := by omega
        have hc14 : c=14 := by omega
        rw [hb10,hc14]
        right; right
        unfold activePermutationHit0338
        have hre : expected 4 10 14=22 := by decide +kernel
        rw [hre]
        exact four_shift_two_active_10_0812
      · have hb12 : b=12 := by omega
        have hc16 : c=16 := by omega
        rw [hb12,hc16]
        right; right
        unfold activePermutationHit0338
        have hre : expected 4 12 16=26 := by decide +kernel
        rw [hre]
        exact four_shift_two_active_12_0812

#print axioms four_shift_two_active_10_0812
#print axioms four_shift_two_active_12_0812
#print axioms four_shift_two_old_hits0812
end RectangularH3.Backwards107
