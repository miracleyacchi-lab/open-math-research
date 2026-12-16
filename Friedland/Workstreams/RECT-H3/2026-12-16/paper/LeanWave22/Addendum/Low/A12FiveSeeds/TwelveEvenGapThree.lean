import TwelveEvenGapThreeRoute
import ShortSeed12_12_15FinalCached

namespace RectangularH3.SubmissionWave22

theorem twelve_even_three_initial {b : ℕ} (hb : 12≤b) (hB : b≤16) (hp : b%2=0) :
    GridSpan 12 b (b+3) (expected 12 b (b+3)) :=
  twelve_even_three_initial_of_seed QuotientBinary.seed_12_12_15 hb hB hp

theorem twelve_even_three_iff :
    (∀ b, 12≤b → b%2=0 → GridSpan 12 b (b+3) (expected 12 b (b+3))) ↔
    TwelveEvenThreeKeys :=
  twelve_even_three_iff_of_seed QuotientBinary.seed_12_12_15

#print axioms twelve_even_three_initial
#print axioms twelve_even_three_iff
end RectangularH3.SubmissionWave22
