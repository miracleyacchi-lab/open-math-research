import Wave21SmallRefined
import SeedThin9_25_27Final

namespace RectangularH3.SubmissionWave23
open SubmissionWave15 SubmissionWave16 SubmissionWave19 SubmissionWave20 SubmissionWave21

theorem nine25gap2_grid : GridSpan 9 25 27 (expected 9 25 27) :=
  QuotientBinary.seed_9_25_27

def nine_final_list23 := dropKey nine_final_list21 25 2

theorem nine_final_iff23 :
    SeedList 9 nine_final_list21 ↔ SeedList 9 nine_final_list23 :=
  seed_list_drop_iff nine25gap2_grid

theorem nine_final_count23 : nine_final_list23.length=8 := by decide +kernel

private theorem seed_restriction :
    (residual9.drop 4).all (fun j =>
      decide (j.1%2=1 → j.2=2 → j.1=15 ∨ j.1=25 ∨ j.1=63)) = true := by decide +kernel

theorem nine_odd_gap2 {b : ℕ} (hb : 9≤b) (hodd : b%2=1)
    (h63 : 63≤b → GridSpan 9 63 65 (expected 9 63 65)) :
    GridSpan 9 b (b+2) (expected 9 b (b+2)) := by
  have hs := ShortPlateau.short_strict_of_gap (a := 9) (b := b) (u := 2)
    (by decide) hb (by decide) (by decide)
  apply short9_noBase hs (by unfold L; omega)
  intro v hv hp hm
  rw [show b+2-b=2 by omega] at hm ⊢
  rcases of_decide_eq_true (List.all_eq_true.mp seed_restriction _ hm)
    (hp.trans hodd) rfl with h|(h|h)
  · change v=15 at h
    subst v
    exact QuotientBinary.seed_9_15_17
  · change v=25 at h
    subst v
    exact nine25gap2_grid
  · change v=63 at h
    subst v
    exact h63 hv

theorem nine_odd_gap2_below63 {b : ℕ} (hb : 9≤b) (hodd : b%2=1) (h : b<63) :
    GridSpan 9 b (b+2) (expected 9 b (b+2)) :=
  nine_odd_gap2 hb hodd (by omega)

theorem nine_odd_gap2_iff :
    (∀ b, 9≤b → b%2=1 → GridSpan 9 b (b+2) (expected 9 b (b+2))) ↔
    GridSpan 9 63 65 (expected 9 63 65) := by
  constructor
  · intro h
    exact h 63 (by decide) (by decide)
  · intro h b hb ho
    exact nine_odd_gap2 hb ho (fun _ => h)

#print axioms nine_final_count23
#print axioms nine_odd_gap2_below63
#print axioms nine_odd_gap2_iff
end RectangularH3.SubmissionWave23
