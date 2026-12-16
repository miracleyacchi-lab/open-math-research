import MiddleResidualShape28
import SmallLowerAssembly27

namespace RectangularH3

/-- Assemble the proved lower part together with the two separately checked
upper fields, without introducing extra assumptions into H3 itself. -/
theorem official_iff_without_narrow_middle_of_upper28
    (narrow : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
      2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c)
    (wide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
      2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c) :
    H3Exact ↔ PaperWithoutNarrowMiddle28 :=
  official_iff_paper_without_smallLower27.trans (paper_middle_reduce28 narrow wide)

#print axioms official_iff_without_narrow_middle_of_upper28
end RectangularH3
