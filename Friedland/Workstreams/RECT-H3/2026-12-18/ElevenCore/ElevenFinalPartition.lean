import ElevenUpperInterface

namespace RectangularH3.ElevenCore

/-- The exact partition in ELEVEN §3. These are the only branches
needed to close the eleven-row case; no generic geometry is asserted. -/
theorem eleven_span_partition (b c E : ℕ) (hb : 11 ≤ b) :
    c ≤ b + 11 ∨ E ≤ 3*b ∨
    (70 ≤ b ∧ 2*(b+9)-5 ≤ c ∧ 3*b < E) ∨
    (600 ≤ b ∧ b+12 ≤ c ∧ c ≤ 2*(b+9)-6) ∨
    (11 ≤ b ∧ b ≤ 69 ∧ b+12 ≤ c ∧ 3*b < E) ∨
    (70 ≤ b ∧ b ≤ 599 ∧ b+12 ≤ c ∧ c ≤ 2*(b+9)-6) := by
  omega

/-- Direct arithmetic input to the eight-row core on the upper flank. -/
theorem eleven_upper_core_height (b E : ℕ) (hb : 70 ≤ b)
    (he : 3*b < E) (hu : E ≤ 4*(b-6)+13) :
    3*(b-6) ≤ E-13 ∧ E-13 ≤ 4*(b-6) := by
  omega

#print axioms eleven_span_partition
#print axioms eleven_upper_core_height

end RectangularH3.ElevenCore
