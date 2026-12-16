import PackedDirectRows20
import PackedLabelsGrid

/-! Combine the checked packed selectors with the actual tangent witness.
The new selector test uses q and the lane index only: it does not quantify
over the labels as well. The cached inverse and scattered Z remain checked
once at each label. -/
namespace RectangularH3.QuotientBinary.Lanes.Direct20
open FastBinary (Tree)

theorem direct_grid {D : Reduced} {U V : Arm} {X Y Z : Tree} {e a b c r : ℕ}
    (hpos : 0<a*b*c) (ho : checkOld D.d a b e r=true)
    (hx : labelsCheck D.d.x X a r=true) (hy : labelsCheck D.d.y Y b r=true)
    (hp : ∀ q<e, labelsRow D X Y a b q=true)
    (hc : checksBounds D.d (e*c) a b r=true)
    (hr : r≤e*c) (ha : a≤2^U.depth) (hb : b≤2^V.depth)
    (hu : sparseCheck U (e*c)=true) (hv : sparseCheck V (e*c)=true)
    (hcu : ∀ q<e, coeffCheck U D.uc (e*c) a q=true)
    (hcv : ∀ q<e, coeffCheck V D.vc (e*c) b q=true)
    (hiu : ∀ t<r, inverseCheck U D.d.u (e*c) a t=true)
    (hiv : ∀ t<r, inverseCheck V D.d.v (e*c) b t=true)
    (hz : ∀ t<r, cachedZ Z D.d.z (e*c) c t=true)
    (hout : ∀ q<e, rowCheck U V Z (e*c) c r q=true) :
    GridSpan a b c r := by
  apply labels_grid hpos ho hx hy hp hc
  intro q hq
  exact row_sound (D:=D) hr ha hb hu hv (hcu q hq) (hcv q hq) hiu hiv hz (hout q hq)

#print axioms direct_grid
end RectangularH3.QuotientBinary.Lanes.Direct20
