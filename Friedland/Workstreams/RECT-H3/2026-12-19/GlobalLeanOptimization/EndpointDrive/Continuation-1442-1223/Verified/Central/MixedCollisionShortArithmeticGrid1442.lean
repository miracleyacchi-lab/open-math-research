import X2MixedCollisionShortGrid1442
import MixedCollisionShortHit1225
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

theorem grid_of_mixed_collision_short_hit1442 {a b c : ℕ} (h : mixedCollisionShortHit1225 a b c) :
    GridSpan a b c (expected a b c) := by
  unfold mixedCollisionShortHit1225 at h
  obtain ⟨ha,h⟩ := h
  let _ : NeZero a := ⟨by omega⟩
  obtain ⟨k,G,y,δ,σ,hk,hka,hc,hG,hD,hK,hOut,hBasic,hMass,hC,
    hShort,h78,hX1a,hX1b,hOrd,h75⟩ := h
  exact RectangularH3.X2.x2_grid_of_mixed_collision_short1442 ha hk hka hc G hG y δ σ
    hD hK hOut hBasic hMass hC hShort h78 hX1a hX1b hOrd h75

#print axioms grid_of_mixed_collision_short_hit1442
end RectangularH3.Backwards107
