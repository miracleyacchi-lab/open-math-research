import Reuse107
import ThirdRunGrid107

namespace RectangularH3.Backwards107
open EarlyTransport46

def pointwiseCatalog : Scope := fun a b c =>
  c=a+b+1 ∧ ThirdSegment107.covers a b = true

theorem pointwise_catalog_valid107 : Valid pointwiseCatalog := by
  rintro a b c _ ⟨rfl,h⟩
  exact ThirdSegment107.catalog_grid h

/-- Eliminate the entire compact catalog from the real third-gap obligation. -/
theorem third_without_catalog107 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (remaining : ThirdTail107 a b → ¬(ThirdSegment107.covers a b = true) → Goal a b (a+b+1)) :
    Goal a b (a+b+1) := by
  apply third_gap_except_tail107 ha hab
  intro ht
  by_cases hd : ThirdSegment107.covers a b = true
  · exact ThirdSegment107.catalog_grid hd
  · exact remaining ht hd

/-- No circular arrow: the catalog consists of actual independent
GridSpan witnesses. The three archived middle signatures remain explicit. -/
theorem official_after_catalog107 (m : Middle) :
    H3Exact ↔ OpenCells (afterHit full pointwiseCatalog) := by
  rw [official_iff_ends, ← all_iff_ends, afterHit_iff pointwise_catalog_valid107]
  exact ⟨cells_of_all, all_of_cells m⟩

#print axioms pointwise_catalog_valid107
#print axioms third_without_catalog107
#print axioms official_after_catalog107
end RectangularH3.Backwards107
