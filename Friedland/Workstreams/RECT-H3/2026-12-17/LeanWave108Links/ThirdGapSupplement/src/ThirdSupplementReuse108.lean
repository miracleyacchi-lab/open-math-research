import ThirdSupplement108
import ThirdGate107

/-! Connect the actual union of the two compact catalogs to the
sign-disjoint third-gap route. No archive geometry is reproved. -/
namespace RectangularH3.EarlyTransport46
open ThirdSegment107

abbrev CompactHit108 (a b : ℕ) : Prop := extendsCatalog a b=true

theorem third_gap_after_compact108 {a b : ℕ} (ha : 4≤a) (hab : a≤b)
    (thin : ∀ s, ThirdThin107 a b s → GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegative107 a b s → ¬CompactHit108 a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_gap_filtered107 ha hab CompactHit108 (fun h => grid_of_extendsCatalog h) thin neg

#print axioms third_gap_after_compact108
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46

theorem after_compact_third108 {P K : Scope} (m : Middle) (w : Archive K) :
    All P ↔ OpenCells (afterHit P (fun a b c =>
      thirdResolved CompactHit108 a b c ∨ historical K a b c)) :=
  all_after_third m w (fun h => ThirdSegment107.grid_of_extendsCatalog h)

#print axioms after_compact_third108
end RectangularH3.Backwards107
