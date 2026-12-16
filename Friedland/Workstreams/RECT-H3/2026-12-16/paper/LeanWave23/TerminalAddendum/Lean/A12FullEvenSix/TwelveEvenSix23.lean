import TwelveEvenSixRoute23
import ShortSeed12_12_18FinalCached

namespace RectangularH3.SubmissionWave23

theorem twelve_even_six_all {b : ℕ} (hb : 12≤b) (hp : b%2=0) :
    GridSpan 12 b (b+6) (expected 12 b (b+6)) :=
  twelve_even_six_of_seed QuotientBinary.seed_12_12_18 hb hp

theorem twelve_sixth_key :
    (∀ b u, (b,u)∈TwelvePrior → GridSpan 12 b (b+u) (expected 12 b (b+u))) ↔
    (∀ b u, (b,u)∈after_12_12_3_6 → GridSpan 12 b (b+u) (expected 12 b (b+u))) :=
  twelve_sixth_key_of_seed QuotientBinary.seed_12_12_18

#print axioms twelve_even_six_all
#print axioms twelve_sixth_key
end RectangularH3.SubmissionWave23
