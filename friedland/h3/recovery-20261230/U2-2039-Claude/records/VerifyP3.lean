import ClaudeP3Close
open RectangularH3 RectangularH3.Backwards107
open RectangularH3.SmallW.Raw.ClaudeP3

example : ∀ {b c d : ℕ}, Strict 5 b c → deficit 5 b c = L 5 b + d → 15 ≤ d → b < 6 * d →
    5 * d ≤ 4 * b + 8 → c = smallRankHigh0225 5 b (expected 5 b c) →
    GridSpan 5 b c (expected 5 b c) ∨
      (b, c) ∈ [(18,30),(19,34),(20,35),(21,37),(22,40),(23,41),(25,46),(38,98)] :=
  fun st eq hd lo hi top => reduceTop st eq hd lo hi top

example : (GridSpan 5 18 30 53 ∧ GridSpan 5 19 34 58 ∧ GridSpan 5 20 35 61 ∧ GridSpan 5 21 37 64 ∧
    GridSpan 5 22 40 68 ∧ GridSpan 5 23 41 71 ∧ GridSpan 5 25 46 78 ∧ GridSpan 5 38 98 134) →
    ∀ {b c d : ℕ}, Strict 5 b c → deficit 5 b c = L 5 b + d → 15 ≤ d → b < 6 * d →
    5 * d ≤ 4 * b + 8 → c = smallRankHigh0225 5 b (expected 5 b c) →
    GridSpan 5 b c (expected 5 b c) :=
  fun h _ _ _ st eq hd lo hi top => closeTop h st eq hd lo hi top

example : ∀ {b c d : ℕ}, Strict 5 b c → deficit 5 b c = L 5 b + d → 15 ≤ d → b < 6 * d →
    5 * d ≤ 4 * b + 8 → GridSpan 5 b c (expected 5 b c) ∨ (b, c) ∈ points13 :=
  fun st eq hd lo hi => reduce13 st eq hd lo hi

#print axioms reduceTop
#print axioms closeTop
#print axioms reduce13
#print axioms reduce8
#print axioms usePaid
#print axioms restCount
#print axioms left8_eq
#print axioms RectangularH3.SmallW.Raw.Pivot.all
#print axioms RectangularH3.SmallW.Raw.fam58
#print axioms RectangularH3.SmallW.Raw.verifiedStarAA
#print axioms RectangularH3.SmallW.Raw.Pivot.count16
