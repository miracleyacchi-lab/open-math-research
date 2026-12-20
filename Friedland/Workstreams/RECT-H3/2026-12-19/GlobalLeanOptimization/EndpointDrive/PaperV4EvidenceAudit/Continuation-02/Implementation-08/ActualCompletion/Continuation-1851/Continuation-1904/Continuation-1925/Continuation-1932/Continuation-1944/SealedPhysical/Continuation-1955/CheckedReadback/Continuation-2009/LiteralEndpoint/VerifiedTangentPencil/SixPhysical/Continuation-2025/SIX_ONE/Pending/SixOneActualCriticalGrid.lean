import SixOneActualUnconditionalGrid
import SixOneLiteralWidthFromDeficit
namespace RectangularH3.FirstAxes.SixOne

theorem actualSixOne_critical_grid {b c : ℕ} (hb : 27 ≤ b)
    (hE : deficit 6 b c = 2*b+1) : GridSpan 6 b c (expected 6 b c) := by
  let k := b/3
  let s := b%3
  have hk : 9 ≤ k := by dsimp [k]; omega
  have hs : s < 3 := Nat.mod_lt b (by decide)
  have hB : 3*k+s=b := by dsimp [k,s]; omega
  have hR : 4*b-1=expected 6 b c := by
    change 6*b-expected 6 b c=2*b+1 at hE
    omega
  rcases literal_six_one_widths hb hE with hc | hc
  · have hc' : 2*b+6-1=c := by omega
    simpa only [hB,hR,hc'] using actualD1_grid_unconditional hk hs (U:=6) (Or.inl rfl)
  · have hc' : 2*b+7-1=c := by omega
    simpa only [hB,hR,hc'] using actualD1_grid_unconditional hk hs (U:=7) (Or.inr rfl)
end RectangularH3.FirstAxes.SixOne
