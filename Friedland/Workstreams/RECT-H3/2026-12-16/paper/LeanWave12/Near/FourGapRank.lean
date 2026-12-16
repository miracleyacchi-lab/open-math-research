import Target
import Mathlib.Tactic.Ring

namespace RectangularH3.OneSided
open scoped Nat

theorem first_gap_rank_four {b : ℕ} (hb : 0 < b) :
    expected 4 b (b+3) = 2*b+1 := by
  unfold expected
  have hd : 4+b+(b+3)-2 = 2*b+5 := by omega
  rw [hd]
  have hm : (2*b+5)*(2*b+1) = 4*b*(b+3)+5 := by ring
  have hl : (2*b+5)*(2*b) < 4*b*(b+3) := by
    have hq : (2*b+5)*(2*b)+2*b = 4*b*(b+3) := by ring
    rw [← hq]
    exact Nat.lt_add_of_pos_right (by omega)
  apply Nat.le_antisymm
  · apply (_root_.ceilDiv_le_iff_le_mul (show 0 < 2*b+5 by omega)).2
    rw [hm]
    omega
  · by_contra! hn
    have h0 : (4*b*(b+3)) ⌈/⌉ (2*b+5) ≤ 2*b := by omega
    have h1 := (_root_.ceilDiv_le_iff_le_mul (show 0 < 2*b+5 by omega)).1 h0
    exact hl.not_ge h1

theorem first_gap_deficit_four {b : ℕ} (hb : 0 < b) :
    deficit 4 b (b+3) = 2*b-1 := by
  rw [deficit,first_gap_rank_four hb]
  omega

#print axioms first_gap_rank_four
#print axioms first_gap_deficit_four
end RectangularH3.OneSided
