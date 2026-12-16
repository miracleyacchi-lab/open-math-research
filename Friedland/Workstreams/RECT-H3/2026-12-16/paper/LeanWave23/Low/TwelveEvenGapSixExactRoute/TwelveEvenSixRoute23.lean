import PencilOrSeedRouter23
import FirstAxis12Filtered
import PencilWideGate
import ShortDropKey

namespace RectangularH3.SubmissionWave23
open SubmissionWave15 SubmissionWave21

/-- Definitionally the Wave22 a=12 list after removal of (12,3). -/
abbrev TwelvePrior :=
  dropKey (residual12.filter
    (fun j => decide (¬ ShortPencil.Wide.Certified 12 j.1 (j.1+j.2)))) 12 3

abbrev after_12_12_3_6 := dropKey TwelvePrior 12 6

private theorem twelve_route_even_six :
    residual12.all (fun j => decide (j.1%2=0 → j.2=6 →
      j.1=12 ∨ ShortPencil.Wide.Certified 12 j.1 (j.1+j.2))) = true := by
  decide +kernel

theorem twelve_even_six_of_seed (seed : GridSpan 12 12 18 65) {b : ℕ} (hb : 12≤b) (hp : b%2=0) :
    GridSpan 12 b (b+6) (expected 12 b (b+6))  :=
  pencil_or_seed_band (a:=12) (i:=12) (u:=6) (p:=0)
    (by decide) (by decide) (by decide) (short12_filtered)
    (by
      intro v hv hp
      exact of_decide_eq_true (List.all_eq_true.mp twelve_route_even_six _ hv) hp rfl)
    seed hb hp

theorem twelve_sixth_key_of_seed (seed : GridSpan 12 12 18 65) :
    (∀ b u, (b,u)∈TwelvePrior → GridSpan 12 b (b+u) (expected 12 b (b+u))) ↔
    (∀ b u, (b,u)∈after_12_12_3_6 → GridSpan 12 b (b+u) (expected 12 b (b+u))) :=
  seed_list_drop_iff seed

theorem twelve_sixth_key_count : after_12_12_3_6.length=68 := by decide +kernel

theorem twelve_even_six_iff :
    (∀ b, 12≤b → b%2=0 → GridSpan 12 b (b+6) (expected 12 b (b+6))) ↔
    GridSpan 12 12 18 65 := by
  constructor
  · intro h; exact h 12 (by decide) (by decide)
  · intro h b hb hp; exact twelve_even_six_of_seed h hb hp

#print axioms twelve_even_six_iff
#print axioms twelve_sixth_key_of_seed
#print axioms twelve_sixth_key_count
end RectangularH3.SubmissionWave23
