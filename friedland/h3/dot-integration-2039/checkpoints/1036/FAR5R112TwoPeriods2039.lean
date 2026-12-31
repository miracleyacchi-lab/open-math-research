import FAR5OriginalTwoPeriodsV32039

open RectangularH3
namespace FACombo.R5

/-- R.5 original seed1/pass1, exact 5 full periods and remainder. -/
theorem grid_r112_of_parts2039 (main:Part 13 13 112 19 11)
    (last:Part 13 13 112 17 10) : GridSpan 13 13 47 112 := by
  apply FACombo.plan [(19,11),(19,11),(19,11),(19,11),(19,11),(17,10)] (by decide) (by decide)
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with h|h|h|h|h|h|h
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact last
  · simp at h

#print axioms grid_r112_of_parts2039
end FACombo.R5
