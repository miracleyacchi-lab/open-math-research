import ShortKey10_10_1
import ShortSeed10_10_13FinalCached
import CriticalLiftG59

namespace RectangularH3.SubmissionWave21
open SubmissionWave16

abbrev after_10_10_1_3 := dropKey after_10_10_1 10 3

theorem ten_third_key :
    SeedList 10 after_10_10_1 ↔ SeedList 10 after_10_10_1_3 :=
  seed_list_drop_iff QuotientBinary.seed_10_10_13

theorem ten_two_key_count : after_10_10_1_3.length=32 := by decide +kernel

private theorem seed_10_12_15 : GridSpan 10 12 15 52 :=
  grid_of_complex (G59.short_width_two (a:=10) (b:=10) (c:=13)
    (by decide) (by decide) (by decide) (by decide)
    (G59.complex_of_grid QuotientBinary.seed_10_10_13))

theorem ten_even_third_through_fourteen {b : ℕ} (hb : 10≤b) (hc : b≤14) (hp : b%2=0) :
    GridSpan 10 b (b+3) (expected 10 b (b+3)) := by
  rcases (show b=10 ∨ b=12 ∨ b=14 by omega) with rfl|rfl|rfl
  · exact QuotientBinary.seed_10_10_13
  · exact seed_10_12_15
  · exact grid_of_complex (G59.short_width_two (a:=10) (b:=12) (c:=15)
      (by decide) (by decide) (by decide) (by decide)
      (G59.complex_of_grid seed_10_12_15))

#print axioms ten_third_key
#print axioms ten_two_key_count
#print axioms ten_even_third_through_fourteen
end RectangularH3.SubmissionWave21
