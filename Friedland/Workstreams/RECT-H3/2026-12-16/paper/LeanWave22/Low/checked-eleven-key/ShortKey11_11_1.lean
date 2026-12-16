import ShortDropKey
import WidthFrom11_11_19
import ShortSeed11_11_12FinalCached

namespace RectangularH3.SubmissionWave22
open SubmissionWave18

abbrev after_11_11_1 := SubmissionWave21.dropKey ShortBands.remaining_11_11_19 11 1

theorem eleven_first_key :
    (∀ b u, (b,u)∈ShortBands.remaining_11_11_19 →
      GridSpan 11 b (b+u) (expected 11 b (b+u))) ↔
    (∀ b u, (b,u)∈after_11_11_1 → GridSpan 11 b (b+u) (expected 11 b (b+u))) :=
  SubmissionWave21.seed_list_drop_iff QuotientBinary.seed_11_11_12

theorem eleven_first_key_count : after_11_11_1.length=57 := by decide +kernel

#print axioms eleven_first_key
#print axioms eleven_first_key_count
end RectangularH3.SubmissionWave22
