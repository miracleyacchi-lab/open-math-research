import PackedThird
import FastParts

namespace RectangularH3.QuotientBinary
open FastBinary (Tree)

def packedTarget (W c q : ℕ) : ℕ := spread (W+1) (2^c-1) c 0 * 2^(q*c)

theorem packed_third_grid {D : Reduced} {w tr : Tree} {a b c e da db r : ℕ}
    (hpos : 0 < a*b*c) (ha : a≤2^da) (hb : b≤2^db)
    (ho : checkOld D.d a b e r=true)
    (ht : ∀ q < e, testTransposeRow D.d tr a b q=true)
    (hp : ∀ q < e, testFastPartsRow D tr a b da db r q=true)
    (hc : ∀ q < e, checkCacheRow D w a b r q=true)
    (hf : ∀ q < e, testPacked D.d w (packedTarget (e*c) c) (e*c) c r q=true) :
    GridSpan a b c r :=
  fastest_grid hpos ha hb ho ht hp hc (fun q hq => packed_fast_ok (hf q hq))

#print axioms packed_third_grid
end RectangularH3.QuotientBinary
