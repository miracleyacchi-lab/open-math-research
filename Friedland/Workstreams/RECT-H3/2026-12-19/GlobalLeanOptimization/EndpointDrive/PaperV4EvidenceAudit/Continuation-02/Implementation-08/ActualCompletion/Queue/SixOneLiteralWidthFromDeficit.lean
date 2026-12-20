import SixOneDeficitNat
import SixOneActualWidthResidue
import Target
namespace RectangularH3.FirstAxes.SixOne
open scoped Nat

theorem literal_six_one_widths {b c : ℕ} (hb : 27 ≤ b)
    (hE : deficit 6 b c=2*b+1) : c=2*b+5 ∨ c=2*b+6 := by
  have hd : 0 < (b + 4) + c := by omega
  have harg : 6+b+c-2 = (b+4)+c := by omega
  have hdef : deficit 6 b c = (6*b)*(b+4)/((b+4)+c) := by
    change 6*b - ((6*b*c) ⌈/⌉ (6+b+c-2)) = _
    rw [harg]
    exact actual_deficit_ceil_to_floor (6*b) (b+4) c hd
  exact actual_oneUnit_widths hb (hdef.symm.trans hE)
end RectangularH3.FirstAxes.SixOne
