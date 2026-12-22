import SixOneLiteralDeficitReadback
import Mathlib.Tactic.Ring

namespace RectangularH3.FirstAxes.SixOne

theorem literal_six_one_widths {b c : ℕ} (hb : 27 ≤ b)
    (hE : deficit 6 b c = 2*b+1) : c = 2*b+5 ∨ c = 2*b+6 := by
  have hE' := (literal_six_one_deficit_floor b c).symm.trans hE
  have hd : 0 < b+4+c := by omega
  have hlow : (2*b+1)*(b+4+c) ≤ 6*b*(b+4) :=
    (Nat.le_div_iff_mul_le hd).mp hE'.ge
  have hhigh : 6*b*(b+4) < (2*b+2)*(b+4+c) := by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    rw [hE']
    omega
  have hleft : (2*b+2)*(3*b+8) ≤ 6*b*(b+4) := by
    calc
      (2*b+2)*(3*b+8) = 6*b*b+22*b+16 := by ring
      _ ≤ 6*b*b+22*b+2*b := Nat.add_le_add_left (by omega) _
      _ = 6*b*(b+4) := by ring
  have hright : 6*b*(b+4) < (2*b+1)*(3*b+11) := by
    calc
      6*b*(b+4) = 6*b*b+24*b := by ring
      _ < 6*b*b+25*b+11 := by omega
      _ = (2*b+1)*(3*b+11) := by ring
  have h₁ : 2*b+5 ≤ c := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_left (2*b+2) (by omega)).trans hleft)) hhigh
  have h₂ : c ≤ 2*b+6 := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_left (2*b+1) (by omega)).trans hlow)) hright
  omega

end RectangularH3.FirstAxes.SixOne
