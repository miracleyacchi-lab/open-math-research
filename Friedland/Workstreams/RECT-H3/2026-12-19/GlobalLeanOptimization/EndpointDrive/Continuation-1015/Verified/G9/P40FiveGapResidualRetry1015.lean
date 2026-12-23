import FourS1CutP390933
import P39FiveGapNarrowRetry0933
import P39FiveInterior0933
namespace RectangularH3.Backwards107
theorem five_p40_gap_five_narrow1015 {b c : ℕ}
 (hs : Strict 5 b c) (ht : c=smallRankHigh0225 5 b (expected 5 b c))
 (hp : scopeAfterFourFirstExcess0933 5 b c) :
 b+6≤c ∨ (b=5 ∧ c=10) ∨
 ∃ m, (m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=15 ∨ m=16 ∨ m=18 ∨ m=21) ∧ b=2*m ∧ c=2*m+5 :=
 five_p39_gap_five_narrow0933 hs ht hp.1
theorem five_p40_interior1015 {b c : ℕ}
 (hs : Strict 5 b c) (ht : c=smallRankHigh0225 5 b (expected 5 b c))
 (hp : scopeAfterFourFirstExcess0933 5 b c) : DirectSmallDeficitInterior0812 5 b c :=
 five_p39_interior0933 hs ht hp.1
#print axioms five_p40_gap_five_narrow1015
#print axioms five_p40_interior1015
end RectangularH3.Backwards107
