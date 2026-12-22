import FiveGapThreeArithmetic0615
import SmallDeficitSpareSlack0258
import OfficialAfterAllPencilSpare0243
import OfficialD2AfterG290203
namespace RectangularH3.Backwards107
open ShortPencil.Wide

/-- The first branch beyond gap two is already in Spare/OddPencil;
a new geometric star search would be redundant. -/
theorem five_gap_three_even_spare0711 {m : ℕ} (hm : 3≤m) (hs : Strict 5 (2*m) (2*m+3)) :
    allPencilSpareHit0243 5 (2*m) (2*m+3) := by
  have he := expected_five_gap_three_even0615 hm
  obtain ⟨_,_,hc,_⟩ := Packet.Multi.Spare.ceiling_bounds hs
  have hCeil : 5*(2*m)*(2*m+3)≤expected 5 (2*m) (2*m+3)*(5+L (2*m) (2*m+3)) := by
    change 5*(2*m)*(2*m+3)≤(5+2*m+(2*m+3)-2)*expected 5 (2*m) (2*m+3) at hc
    rw [show 5+L (2*m) (2*m+3)=5+2*m+(2*m+3)-2 by unfold L;omega,
      Nat.mul_comm (expected 5 (2*m) (2*m+3))]
    exact hc
  exact Or.inr (Or.inl ((spare_owner_slack_iff0258 (by decide : 0<5) hCeil).mpr (by
    rw [he,Nat.mul_mod_right,zero_mul]
    exact Nat.zero_le _)))

theorem five_gap_three_odd_pencil0711 {m : ℕ} (hm : 2≤m) :
    oddPencilActualHit2320 5 (2*m+1) (2*m+4) := by
  unfold oddPencilActualHit2320
  rw [expected_five_gap_three_odd0615 hm]
  apply Or.inr
  apply Or.inl
  refine ⟨by omega,by omega,5,3,by omega,by decide,by decide,?_,?_,by decide,?_⟩
  · rw [show (2*m+1)/2=m by omega, Nat.mul_comm m 5]
  · unfold L
    omega
  · have h1 : 2*m+4-3=2*m+1 := by omega
    have h2 : 5*m+3-3=5*m := by omega
    rw [h1,h2]
    omega

#print axioms five_gap_three_even_spare0711
#print axioms five_gap_three_odd_pencil0711
end RectangularH3.Backwards107
