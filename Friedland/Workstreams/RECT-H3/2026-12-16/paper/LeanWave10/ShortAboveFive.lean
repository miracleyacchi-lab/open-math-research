import ShortSeedDispatch
import ShortLowFive

namespace RectangularH3.SubmissionWave10

theorem short_remaining_from_six (seeds : ShortSeedsAbove 5) :
    ∀ a b c, Strict a b c → c≤L a b → GridSpan a b c (expected a b c) :=
  short_of_low_and_seeds shortThroughFive seeds

#print axioms short_remaining_from_six
end RectangularH3.SubmissionWave10
