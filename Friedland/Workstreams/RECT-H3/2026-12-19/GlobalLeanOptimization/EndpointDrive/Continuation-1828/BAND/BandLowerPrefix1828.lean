import BandCanonicalU1624
namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix
open scoped BigOperators

/-- Only the positions at or below the diagonal of the same physical U*R. -/
def rowLowerChecked1828 (r : Fin 120) : Prop :=
  ∀ (t : Ot) (k : Gt), 10*t.val+k.val ≤ r.val →
    (∑ j : Dt × Qt, (canonU1624 r j : ZMod 1009) * donorReduced1522 L H pi eta j (t,k)) =
      if 10*t.val+k.val = r.val then 1 else 0

theorem row_lower_of_full1828 {r : Fin 120} (h : rowChecked1624 r) : rowLowerChecked1828 r :=
  fun t k _ => h t k

theorem upper_half_omission1828 (r : Fin 120) (hR : r.val < 60)
    (t : Ot) (k : Gt) (h : 10*t.val+k.val ≤ r.val) : t.val < 6 := by omega
#print axioms row_lower_of_full1828
#print axioms upper_half_omission1828
end RectangularH3.BandCoordinate.Mixed1522
