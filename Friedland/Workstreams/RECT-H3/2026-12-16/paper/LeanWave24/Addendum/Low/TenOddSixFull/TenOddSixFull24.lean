import TenOddSix24
import SeedThin10_29_35Final

namespace RectangularH3.SubmissionWave24

theorem ten_odd_six_all {b : ℕ} (hb : 10≤b) (hp : b%2=1) :
    GridSpan 10 b (b+6) (expected 10 b (b+6)) :=
  ten_odd_six_iff.mpr QuotientBinary.seed_10_29_35 b hb hp

#print axioms ten_odd_six_all
end RectangularH3.SubmissionWave24
