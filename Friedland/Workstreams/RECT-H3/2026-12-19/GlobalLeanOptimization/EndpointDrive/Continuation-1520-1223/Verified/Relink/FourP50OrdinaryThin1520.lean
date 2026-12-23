import FourP50Long1225
import FourLongOrdinary1520
namespace RectangularH3.Backwards107
open RectangularH3.Four.V24

/-- Actual P50 long sole nonpaired consumption, using the scope-free
accepted general GridSpan. No import of the whole P50 budget theorem. -/
theorem four_p50_ordinary_grid1520 {b c:ℕ} (hs:Strict 4 b c)
    (hp:scopeAfterFiveM181140 4 b c) (hb:10≤b)
    (hNP:¬Paired1225 b c) : GridSpan 4 b c (expected 4 b c) := by
  apply four_long_ordinary_grid1520 hs hb _ hNP
  have hlong:=four_p50_long1225 hs hp
  by_contra! hn
  have he:c=b+3 := by omega
  have hh:fourShortShiftHit2253 4 b c := ⟨rfl,by omega,he⟩
  have hm:p50ActualCutList1140[79]'(by decide) ∈ p50ActualCutList1140 := List.getElem_mem _
  have hm':fourShortShiftHit2253 ∈ p50ActualCutList1140 := hm
  exact (p50_scope_no_hit1140 hp _ hm') hh

#print axioms four_p50_ordinary_grid1520
end RectangularH3.Backwards107
