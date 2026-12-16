import ShortDropKey
import PencilWideSmall
import ShortSeed10_10_11FinalCached

namespace RectangularH3.SubmissionWave21
open SubmissionWave16 SubmissionWave19

abbrev after_10_10_1 := dropKey (ShortPencil.Wide.remaining 10 remaining10) 10 1

theorem ten_first_key :
    SeedList 10 (ShortPencil.Wide.remaining 10 remaining10) ↔ SeedList 10 after_10_10_1 :=
  seed_list_drop_iff QuotientBinary.seed_10_10_11

theorem ten_first_key_count : after_10_10_1.length=33 := by decide +kernel


/-- The actual seed also covers the next even width by the G59 lift. -/
theorem ten_even_first_through_twelve {b : ℕ} (hb : 10≤b) (hc : b≤12) (hp : b%2=0) :
    GridSpan 10 b (b+1) (expected 10 b (b+1)) := by
  rcases (show b=10 ∨ b=12 by omega) with rfl|rfl
  · exact QuotientBinary.seed_10_10_11
  · exact grid_of_complex (G59.short_width_two (a:=10) (b:=10) (c:=11)
      (by decide) (by decide) (by decide) (by decide)
      (G59.complex_of_grid QuotientBinary.seed_10_10_11))

#print axioms ten_even_first_through_twelve

#print axioms ten_first_key
#print axioms ten_first_key_count
end RectangularH3.SubmissionWave21
