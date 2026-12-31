import Repeat
open RectangularH3
namespace FACombo.R5

-- Source-only conditional period arithmetic, not a proof of either Part.
theorem grid_r119_2039 (main : Part 13 13 119 25 13)
    (last : Part 13 13 119 19 10) : GridSpan 13 13 57 119 := by
  apply FACombo.plan [(25,13),(25,13),(25,13),(25,13),(19,10)] (by decide) (by decide)
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with h|h|h|h|h|h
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

theorem grid_r126_2039 (main : Part 13 13 126 43 19)
    (last : Part 13 13 126 40 18) : GridSpan 13 13 70 126 := by
  apply FACombo.plan [(43,19),(43,19),(40,18)] (by decide) (by decide)
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with h|h|h|h
  · subst z
    exact main
  · subst z
    exact main
  · subst z
    exact last
  · simp at h
#print axioms grid_r119_2039
#print axioms grid_r126_2039
end FACombo.R5
