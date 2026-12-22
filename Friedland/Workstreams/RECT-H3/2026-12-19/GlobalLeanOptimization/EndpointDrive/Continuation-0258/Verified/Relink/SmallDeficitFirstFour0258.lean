import SmallDeficitSpareSlack0258
import OfficialAfterAllPencilSpare0243

namespace RectangularH3.Backwards107

/-- On the entire a=4 lower-clamped plateau, the Spare owner is the middle
    axis. The witness is geometric, not a count of possible b values. -/
theorem small_deficit_four_lower_spare_hit0258 {b c : Nat} (hs : Strict 4 b c)
    (hLo : smallRankLow0225 4 b (expected 4 b c)=b+1) :
    allPencilSpareHit0243 4 b c := by
  have hb := hs.ordered₁
  have hE := ((rank_window_saturation0258 hs).2).mp hLo
  have hD : L 4 b+(b+1)=2*b+3 := by unfold L; omega
  rw [hD] at hE
  have hFloor : 4*b*L 4 b/(2*b+3)=2*b := by
    have hpos : 0<2*b+3 := by omega
    have hL : L 4 b=b+2 := by unfold L; omega
    rw [hL]
    apply Nat.le_antisymm
    · have h : 4*b*(b+2)/(2*b+3)<2*b+1 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by
          rw [←show 4*b*(b+2)+3=(2*b+1)*(2*b+3) by ring]; omega)
      omega
    · apply (Nat.le_div_iff_mul_le hpos).mpr
      have h : (2*b)*(2*b+3)+2*b=4*b*(b+2) := by ring
      omega
  have hR : expected 4 b c=2*b := by rw [hFloor] at hE; unfold deficit at hE; omega
  obtain ⟨_,_,hc,_⟩ := Packet.Multi.Spare.ceiling_bounds hs
  have hAb : 4+b+c-2=b+L 4 c := by unfold L; omega
  have hCeil : b*4*c≤expected 4 b c*(b+L 4 c) := by
    change 4*b*c≤(4+b+c-2)*expected 4 b c at hc
    rw [←hAb,Nat.mul_comm b 4,Nat.mul_comm (expected 4 b c)]
    exact hc
  exact Or.inr (Or.inr ((spare_owner_slack_iff0258 (by omega : 0<b) hCeil).mpr (by
    rw [hR,Nat.mul_mod_left,zero_mul]; exact Nat.zero_le _)))

theorem small_deficit_four_lower_grid0258 {b c : Nat} (hs : Strict 4 b c)
    (hLo : smallRankLow0225 4 b (expected 4 b c)=b+1) :
    GridSpan 4 b c (expected 4 b c) :=
  allPencilSpareHit_valid_0243 hs (small_deficit_four_lower_spare_hit0258 hs hLo)

#print axioms small_deficit_four_lower_spare_hit0258
#print axioms small_deficit_four_lower_grid0258
end RectangularH3.Backwards107
