import NineOddGapTwo23

namespace RectangularH3.SubmissionWave23
open SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave21

def NineOddBand (g : ℕ) : Prop :=
  ∀ b, 9≤b → b%2=1 → GridSpan 9 b (b+g) (expected 9 b (b+g))

theorem nine_odd_band_of_outstanding {g : ℕ} (hg : 0<g) (hu : g+2<9)
    (need : ∀ w b, w≤b → b%2=1 → w%2=1 → (w,g)∈NineFinal.outstanding9 →
      GridSpan 9 w (w+g) (expected 9 w (w+g))) :
    NineOddBand g := by
  intro b hb ho
  apply short9_noBase (ShortPlateau.short_strict_of_gap (by decide) hb hg hu)
    (by unfold L;omega)
  intro v hv hp hm
  rw [show b+g-b=g by omega] at hm ⊢
  by_cases hc : (v,g)∈NineFinal.checked9
  · exact NineFinal.checked9_grid _ _ hc
  · exact need _ _ hv ho (hp.trans ho) (List.mem_filter.mpr ⟨hm,decide_eq_true hc⟩)

private theorem third_seeds :
    NineFinal.outstanding9.all (fun j => decide
      (j.1%2=1 → j.2=3 → j.1=25 ∨ j.1=85)) = true := by decide +kernel

theorem nine_odd_gap3_two_seeds :
    NineOddBand 3 ↔
      (GridSpan 9 25 28 (expected 9 25 28) ∧ GridSpan 9 85 88 (expected 9 85 88)) := by
  constructor
  · intro h
    exact ⟨h 25 (by decide) (by decide),h 85 (by decide) (by decide)⟩
  · rintro ⟨h25,h85⟩
    apply nine_odd_band_of_outstanding (by decide) (by decide)
    intro w b _ _ ho hm
    rcases of_decide_eq_true (List.all_eq_true.mp third_seeds _ hm) ho rfl with h|h
    · change w=25 at h; subst w; exact h25
    · change w=85 at h; subst w; exact h85

private theorem fourth_seeds :
    NineFinal.outstanding9.all (fun j => decide
      (j.1%2=1 → j.2=4 → j.1=25 ∨ j.1=143)) = true := by decide +kernel

theorem nine_odd_gap4_two_seeds :
    NineOddBand 4 ↔
      (GridSpan 9 25 29 (expected 9 25 29) ∧ GridSpan 9 143 147 (expected 9 143 147)) := by
  constructor
  · intro h
    exact ⟨h 25 (by decide) (by decide),h 143 (by decide) (by decide)⟩
  · rintro ⟨h25,h143⟩
    apply nine_odd_band_of_outstanding (by decide) (by decide)
    intro w b _ _ ho hm
    rcases of_decide_eq_true (List.all_eq_true.mp fourth_seeds _ hm) ho rfl with h|h
    · change w=25 at h; subst w; exact h25
    · change w=143 at h; subst w; exact h143

#print axioms nine_odd_gap3_two_seeds
#print axioms nine_odd_gap4_two_seeds
end RectangularH3.SubmissionWave23
