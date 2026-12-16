import FourOddThree

namespace RectangularH3.Four

/-- Once the first fixed witness has been verified, only the other two
four-row second-deficit formats remain. Kept separate from the numerical
shards so no huge combined import is required. -/
theorem four_second_except_last_two
    (hFirst : GridSpan 4 11 25 (expected 4 11 25)) {b c : ℕ}
    (h : Strict 4 b c) (hE : deficit 4 b c=L 4 b+2)
    (hLast : (b,c)≠(25,66) ∧ (b,c)≠(27,72)) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases he : (b,c)=(11,25)
  · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact hFirst
  · exact four_second_except_pressure h hE (by
      rintro (he'|he'|he')
      · exact he he'
      · exact hLast.1 he'
      · exact hLast.2 he')

#print axioms four_second_except_last_two
end RectangularH3.Four
