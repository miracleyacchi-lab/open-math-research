import PacketRankJump

namespace RectangularH3.Packet.RankJump

theorem complex_of_grid {a b c r : ℕ} (h : GridSpan a b c r) : ComplexSpan a b c r := by
  obtain ⟨x,y,z,hs⟩ := h
  exact ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t l => (z t l).val, hs⟩

theorem grid_jump {a b c r k : ℕ} (ha : k≤a) (hb : k≤b)
    (hr : (a-k)*(b-k)≤r) (h : GridSpan a b c r) :
    GridSpan a b (c+1) (r+k) := by
  have ea : k+(a-k)=a := by omega
  have eb : k+(b-k)=b := by omega
  have hs := complex_of_grid h
  rw [← ea,← eb] at hs ⊢
  exact grid_of_complex (jump hs hr)

theorem expected_jump {a b c k : ℕ} (ha : k≤a) (hb : k≤b)
    (hr : (a-k)*(b-k)≤expected a b c)
    (he : expected a b (c+1) = expected a b c + k)
    (h : GridSpan a b c (expected a b c)) :
    GridSpan a b (c+1) (expected a b (c+1)) := by
  rw [he]
  exact grid_jump ha hb hr h

#print axioms expected_jump
end RectangularH3.Packet.RankJump
