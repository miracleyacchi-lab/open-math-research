import Wave10Routes
import CriticalLiftG59

namespace RectangularH3.SubmissionWave10

theorem shortFromSeeds : ShortFromSeeds :=
  fun h _ _ _ hs hc => G59.short_upper_of_seeds h hs hc

#print axioms shortFromSeeds
end RectangularH3.SubmissionWave10
