import Early37Book
import Early37DualJoined

namespace RectangularH3.Middle37
open Middle29 Middle36.Census SplitBatch27.Upper35

def scales : Router where
  test a b c := Dual.rows.any (Dual.inRange a b c)
  correct _ _ _ _ h := Dual.found h

def atlas := ribbons.fusion scales

theorem exact_with_atlas : H3Exact ↔
    ∀ a b c, Strict a b c → atlas.hit a b c=false →
      GridSpan a b c (expected a b c) := atlas.official

theorem atlas_keys {a b : ℕ} (hw : Wing a b) :
    DeficitEnds a b ↔ ∀ d∈atlas.pending a b,
      GridSpan a b (endFor a b d) (expected a b (endFor a b d)) :=
  atlas.pending_iff hw

#print axioms scales
#print axioms atlas
#print axioms exact_with_atlas
#print axioms atlas_keys
#eval Dual.rows.foldl (fun i x => auditRow i x.a x.b x.lo x.hi x.r) ({} : Counter)
end RectangularH3.Middle37
