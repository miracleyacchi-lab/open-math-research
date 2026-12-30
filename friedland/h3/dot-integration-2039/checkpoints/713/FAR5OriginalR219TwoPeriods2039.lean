import FAR5OriginalTwoPeriodsV32039
open RectangularH3
namespace FACombo.R5
/-- Conditional exact original P.4 period assembly for the retained r219 key.
The genuine Part witnesses must still be supplied; nothing computational is
assumed beyond the explicit two Part hypotheses. -/
theorem grid_r219_2039 (main:Part 13 22 219 67 34) (last:Part 13 22 219 18 10) :
    GridSpan 13 22 107 219 := by
  apply FACombo.plan [(67,34),(67,34),(67,34),(18,10)] (by decide) (by decide)
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with h|h|h|h|h
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact last
  · simp at h
#print axioms grid_r219_2039
end FACombo.R5
