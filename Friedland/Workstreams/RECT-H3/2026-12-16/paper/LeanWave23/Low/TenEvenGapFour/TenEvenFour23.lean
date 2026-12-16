import PencilOrSeedRouter23
import TenRoster23
import ShortSeed10_10_14FinalCached

/-! A single early seed completes a full parity class, since later required
first skips at the same gap are proved by the genuine pencil gate. -/
namespace RectangularH3.SubmissionWave23
open SubmissionWave15 SubmissionWave21

private theorem ten_route_even_four :
    residual10.all (fun j => decide (j.1%2=0 → j.2=4 →
      j.1=10 ∨ ShortPencil.Wide.Certified 10 j.1 (j.1+j.2))) = true := by
  decide +kernel

theorem ten_even_four_all {b : ℕ} (hb : 10≤b) (hp : b%2=0) :
    GridSpan 10 b (b+4) (expected 10 b (b+4))  :=
  pencil_or_seed_band (a:=10) (i:=10) (u:=4) (p:=0)
    (by decide) (by decide) (by decide) (short10_filtered)
    (by
      intro v hv hp
      exact of_decide_eq_true (List.all_eq_true.mp ten_route_even_four _ hv) hp rfl)
    QuotientBinary.seed_10_10_14 hb hp

theorem ten_fourth_key :
    (∀ b u, (b,u)∈TenPrior → GridSpan 10 b (b+u) (expected 10 b (b+u))) ↔
    (∀ b u, (b,u)∈after_10_10_1_3_4 → GridSpan 10 b (b+u) (expected 10 b (b+u))) :=
  seed_list_drop_iff QuotientBinary.seed_10_10_14

theorem ten_fourth_key_count : after_10_10_1_3_4.length=31 := by decide +kernel

#print axioms ten_even_four_all
#print axioms ten_fourth_key
#print axioms ten_fourth_key_count
end RectangularH3.SubmissionWave23
