import X2MixedShortGrid1015
import MixedShortHit0853
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

theorem grid_of_mixed_short_hit1015 {a b c : ℕ} (h : mixedShortHit0853 a b c) :
    GridSpan a b c (expected a b c) := by
  unfold mixedShortHit0853 at h
  obtain ⟨ha,h⟩ := h
  let _ : NeZero a := ⟨by omega⟩
  obtain ⟨k,G,y,δ,σ,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
    hShort,h78,hX1a,hX1b,hOrd,h75⟩ := h
  exact RectangularH3.X2.x2_grid_of_mixed_short1015 ha hk hka hc0 hc1 hc2 G hG y δ σ
    hD hK hOut hBasic hMass hC hShort h78 hX1a hX1b hOrd h75

#print axioms grid_of_mixed_short_hit1015
end RectangularH3.Backwards107
