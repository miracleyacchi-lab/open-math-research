import RectFirstGap
import PureFirstGap
import Mathlib.Tactic.Linarith

namespace RectangularH3.OneSided
open scoped Nat

theorem a4_first_gap_rank (b : ℕ) (hb : 0 < b) :
    expected 4 b (b+3) = 2*b+1 := by
  unfold expected
  have den : 4+b+(b+3)-2 = 2*b+5 := by omega
  rw [den]
  have hpos : 0 < 2*b+5 := by omega
  have hi : 4*b*(b+3) ≤ (2*b+5)*(2*b+1) := by nlinarith
  have hlo : (2*b+5)*(2*b) < 4*b*(b+3) := by nlinarith
  have hA := (_root_.ceilDiv_le_iff_le_mul hpos).mpr hi
  have hB : ¬ (4*b*(b+3)) ⌈/⌉ (2*b+5) ≤ 2*b :=
    fun h => (not_le_of_gt hlo) ((_root_.ceilDiv_le_iff_le_mul hpos).mp h)
  omega

theorem a4_first_gap_partial (b : ℕ) (hb : 4 ≤ b)
    (h : b%3=0 ∨ b%3=2) : GridSpan 4 b (b+3) (expected 4 b (b+3)) := by
  rw [a4_first_gap_rank b (by omega)]
  let q := b/3
  rcases h with h | h
  · have he : b=3*q := by omega
    have hq : 0<q := by omega
    rw [he]
    exact b_multiple_three_first_gap q hq
  · have he : b=3*q+2 := by omega
    rw [he]
    exact b_mod_two_first_gap q

#print axioms a4_first_gap_partial
end RectangularH3.OneSided
