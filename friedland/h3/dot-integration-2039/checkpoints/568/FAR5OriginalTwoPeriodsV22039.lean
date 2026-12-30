import Repeat
open RectangularH3
namespace FACombo.R5

/-- Historical R.5 exact cost, so the original Repeat.plan theorem
suffices directly; no generic padding theorem or alternate rank route. -/
theorem grid_r192_2039 (main:Part 13 21 192 81 49) (last:Part 13 21 192 30 19) :
    GridSpan 13 21 75 192 := by
  apply FACombo.plan [(81,49),(81,49),(30,19)] (by decide) (by decide)
  intro z hz
  simp only [List.mem_cons,List.mem_singleton] at hz
  rcases hz with h|h|h
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact last

/-- Historical P.4 exact cost and exact remainder. -/
theorem grid_r207_2039 (main:Part 13 21 207 33 17) (last:Part 13 21 207 9 5) :
    GridSpan 13 21 100 207 := by
  apply FACombo.plan [(33,17),(33,17),(33,17),(33,17),(33,17),(33,17),(9,5)] (by decide) (by decide)
  intro z hz
  simp only [List.mem_cons,List.mem_singleton] at hz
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
    exact main
  · subst z
    exact last

#print axioms grid_r192_2039
#print axioms grid_r207_2039
end FACombo.R5
