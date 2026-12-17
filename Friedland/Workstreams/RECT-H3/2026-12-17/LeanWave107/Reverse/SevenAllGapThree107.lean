import SevenPacketB20W106
import SevenPacketB21W106
import SevenPacketB22W106
import SevenPacketB23W106
import SevenPacketB24W106
import SevenPacketB25W106
import SevenPacketB26W106
import SevenPacketB27W106
import SevenPacketB28W106
import SevenPacketB29W106
import SevenPacketB30W106
import SevenPacketB31W106
import SevenPacketB32W106
import SevenPacketB33W106
import SevenPacketB34W106
import SevenPacketB35W106
import SevenPacketB36W106
import SevenPacketB37W106
import SevenPacketB38W106
import SevenPacketB39W106
import SevenPacketB40W106
import SevenPacketB42W106
import SevenPacketB44W106
import SevenPacketB46W106
import SevenPacketB48W106
import SevenPacketB50W106
import SevenPacketB52W106
import SevenPacketB54W106
import SevenPacketB56W106
import SevenPacketB58W106
import SevenPacketB60W106
import SevenPacketB62W106
import SevenPacketB64W106
import SevenPacketB66W106
import SevenPacketB68W106
import SevenPacketB70W106
import SevenPacketB72W106
import SevenPacketB74W106
import SevenPacketB76W106
import SevenPacketB78W106
import SevenPacketB80W106
import SevenPacketB82W106
import SevenPacketB84W106
import SevenPacketB86W106
import SevenPacketB88W106
import SevenPacketB90W106
import SevenPacketB92W106
import SevenPacketB94W106
import SevenPacketB96W106
import SevenPacketB98W106
import SevenPacketB100W106
import SevenPacketB102W106
import SevenPacketB104W106
import SevenPacketB106W106
import SevenPacketB108W106
import SevenPacketB110W106
import SevenPacketB112W106
import SevenPacketB114W106
import SevenPacketB116W106
import SevenPacketB118W106
import SevenPacketB120W106
import SevenPacketB122W106
import SevenPacketB124W106
import SevenPacketB126W106
import SevenPacketB128W106
import SevenPacketB130W106
import SixEightGapThree104
import ThirdSmallExactGates104
import ThirdDirectFourUnified103
namespace RectangularH3.EarlyTransport46

/- Rather than a single Presburger formula enumerating a 66-way disjunction
   (which previously exceeded the memory limit), recurse on two contiguous
   integer intervals. Only the arithmetic for gluing adjacent endpoints is
   proved here, not the already kernel-checked geometric witnesses. -/
private theorem join107 {P : Nat → Prop} {lo hi : Nat} (head : P lo)
    (tail : ∀ j, lo+1 ≤ j → j ≤ hi → P j) : ∀ j, lo ≤ j → j ≤ hi → P j := by
  intro j h hj
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact head
  · exact tail j hlt hj

private abbrev SevenGoal107 (b : Nat) :=
  GridSpan 7 b (7+b+1) (expected 7 b (7+b+1))

private theorem dense107 : ∀ j, 20 ≤ j → j ≤ 40 → SevenGoal107 j :=
  join107 (P := SevenGoal107) (lo := 20) (hi := 40) SevenPacket106.B20.grid <|
  join107 (P := SevenGoal107) (lo := 21) (hi := 40) SevenPacket106.B21.grid <|
  join107 (P := SevenGoal107) (lo := 22) (hi := 40) SevenPacket106.B22.grid <|
  join107 (P := SevenGoal107) (lo := 23) (hi := 40) SevenPacket106.B23.grid <|
  join107 (P := SevenGoal107) (lo := 24) (hi := 40) SevenPacket106.B24.grid <|
  join107 (P := SevenGoal107) (lo := 25) (hi := 40) SevenPacket106.B25.grid <|
  join107 (P := SevenGoal107) (lo := 26) (hi := 40) SevenPacket106.B26.grid <|
  join107 (P := SevenGoal107) (lo := 27) (hi := 40) SevenPacket106.B27.grid <|
  join107 (P := SevenGoal107) (lo := 28) (hi := 40) SevenPacket106.B28.grid <|
  join107 (P := SevenGoal107) (lo := 29) (hi := 40) SevenPacket106.B29.grid <|
  join107 (P := SevenGoal107) (lo := 30) (hi := 40) SevenPacket106.B30.grid <|
  join107 (P := SevenGoal107) (lo := 31) (hi := 40) SevenPacket106.B31.grid <|
  join107 (P := SevenGoal107) (lo := 32) (hi := 40) SevenPacket106.B32.grid <|
  join107 (P := SevenGoal107) (lo := 33) (hi := 40) SevenPacket106.B33.grid <|
  join107 (P := SevenGoal107) (lo := 34) (hi := 40) SevenPacket106.B34.grid <|
  join107 (P := SevenGoal107) (lo := 35) (hi := 40) SevenPacket106.B35.grid <|
  join107 (P := SevenGoal107) (lo := 36) (hi := 40) SevenPacket106.B36.grid <|
  join107 (P := SevenGoal107) (lo := 37) (hi := 40) SevenPacket106.B37.grid <|
  join107 (P := SevenGoal107) (lo := 38) (hi := 40) SevenPacket106.B38.grid <|
  join107 (P := SevenGoal107) (lo := 39) (hi := 40) SevenPacket106.B39.grid <|
  join107 (P := SevenGoal107) (lo := 40) (hi := 40) SevenPacket106.B40.grid <|
  fun _ _ _ => by omega

private theorem even107 : ∀ j, 21 ≤ j → j ≤ 65 → SevenGoal107 (2*j) :=
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 21) (hi := 65) SevenPacket106.B42.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 22) (hi := 65) SevenPacket106.B44.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 23) (hi := 65) SevenPacket106.B46.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 24) (hi := 65) SevenPacket106.B48.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 25) (hi := 65) SevenPacket106.B50.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 26) (hi := 65) SevenPacket106.B52.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 27) (hi := 65) SevenPacket106.B54.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 28) (hi := 65) SevenPacket106.B56.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 29) (hi := 65) SevenPacket106.B58.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 30) (hi := 65) SevenPacket106.B60.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 31) (hi := 65) SevenPacket106.B62.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 32) (hi := 65) SevenPacket106.B64.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 33) (hi := 65) SevenPacket106.B66.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 34) (hi := 65) SevenPacket106.B68.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 35) (hi := 65) SevenPacket106.B70.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 36) (hi := 65) SevenPacket106.B72.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 37) (hi := 65) SevenPacket106.B74.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 38) (hi := 65) SevenPacket106.B76.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 39) (hi := 65) SevenPacket106.B78.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 40) (hi := 65) SevenPacket106.B80.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 41) (hi := 65) SevenPacket106.B82.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 42) (hi := 65) SevenPacket106.B84.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 43) (hi := 65) SevenPacket106.B86.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 44) (hi := 65) SevenPacket106.B88.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 45) (hi := 65) SevenPacket106.B90.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 46) (hi := 65) SevenPacket106.B92.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 47) (hi := 65) SevenPacket106.B94.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 48) (hi := 65) SevenPacket106.B96.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 49) (hi := 65) SevenPacket106.B98.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 50) (hi := 65) SevenPacket106.B100.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 51) (hi := 65) SevenPacket106.B102.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 52) (hi := 65) SevenPacket106.B104.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 53) (hi := 65) SevenPacket106.B106.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 54) (hi := 65) SevenPacket106.B108.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 55) (hi := 65) SevenPacket106.B110.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 56) (hi := 65) SevenPacket106.B112.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 57) (hi := 65) SevenPacket106.B114.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 58) (hi := 65) SevenPacket106.B116.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 59) (hi := 65) SevenPacket106.B118.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 60) (hi := 65) SevenPacket106.B120.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 61) (hi := 65) SevenPacket106.B122.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 62) (hi := 65) SevenPacket106.B124.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 63) (hi := 65) SevenPacket106.B126.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 64) (hi := 65) SevenPacket106.B128.grid <|
  join107 (P := fun k => SevenGoal107 (2*k)) (lo := 65) (hi := 65) SevenPacket106.B130.grid <|
  fun _ _ _ => by omega

theorem third_gap_seven_all107 {b : Nat} (hb : 7 ≤ b) :
    GridSpan 7 b (7+b+1) (expected 7 b (7+b+1)) := by
  by_cases hlo : b ≤ 19
  · exact third_gap_low_widths_7_104 b hb hlo
  by_cases hdir : (b%2=0 ∧ 132≤b) ∨ (b%2=1 ∧ 41≤b)
  · exact third_gap_direct_four_unified103 (by decide) (by omega) ((third_seven_direct_iff104 b).2 hdir)
  by_cases hd : b ≤ 40
  · exact dense107 b (by omega) hd
  have h := even107 (b/2) (by omega) (by omega)
  rw [show 2*(b/2) = b by omega] at h
  exact h

#print axioms third_gap_seven_all107
end RectangularH3.EarlyTransport46
