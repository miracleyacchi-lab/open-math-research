import ClosedPlateau
import StableMatchingTails
import PencilWideGate

/-!
The third short gap at a=12 and even widths: exact routing into
closed plateaus, with no dependence on an earlier unresolved
plateau for a later known one.
-/
namespace RectangularH3.SubmissionWave22
open Boundary.Matching

private theorem twelve_14_17 : GridSpan 12 14 17 (expected 12 14 17) :=
  grid_of_cover ⟨by decide,by decide,by decide,by decide⟩
    (by unfold Covers Gate maxOwners L expected; decide)

private theorem twelve_40_43 : GridSpan 12 40 43 (expected 12 40 43) :=
  ShortPencil.Wide.certified_grid (by decide)

theorem twelve_even_three_initial_of_seed
    (first : GridSpan 12 12 15 59) {b : ℕ} (hb : 12≤b) (hB : b≤16) (hp : b%2=0) :
    GridSpan 12 b (b+3) (expected 12 b (b+3)) := by
  by_cases h : b=12
  · subst b; exact first
  · exact grid_on_closed_plateau (a:=12) (e:=14) (u:=3) (n:=1)
      (by decide) (by decide) (by decide) (by decide) (by omega) hB hp
      (by decide) twelve_14_17

theorem twelve_even_three_middle {b : ℕ} (hb : 40≤b) (hB : b≤60) (hp : b%2=0) :
    GridSpan 12 b (b+3) (expected 12 b (b+3)) :=
  grid_on_closed_plateau (a:=12) (e:=40) (u:=3) (n:=10)
    (by decide) (by decide) (by decide) (by decide) hb hB hp (by decide) twelve_40_43

structure TwelveEvenThreeKeys : Prop where
  at18 : GridSpan 12 18 21 93
  at22 : GridSpan 12 22 25 116
  at28 : GridSpan 12 28 31 151
  at62 : GridSpan 12 62 65 353
  at130 : GridSpan 12 130 133 760

theorem twelve_even_three_iff_of_seed (first : GridSpan 12 12 15 59) :
    (∀ b, 12≤b → b%2=0 → GridSpan 12 b (b+3) (expected 12 b (b+3))) ↔
    TwelveEvenThreeKeys := by
  constructor
  · intro h
    exact ⟨h 18 (by decide) (by decide),h 22 (by decide) (by decide),h 28 (by decide) (by decide),
      h 62 (by decide) (by decide),h 130 (by decide) (by decide)⟩
  · intro h b hb hp
    by_cases h16 : b≤16
    · exact twelve_even_three_initial_of_seed first hb h16 hp
    by_cases h20 : b≤20
    · exact grid_on_closed_plateau (a:=12) (e:=18) (u:=3) (n:=1)
        (by decide) (by decide) (by decide) (by decide) (by omega) h20 hp (by decide) h.at18
    by_cases h26 : b≤26
    · exact grid_on_closed_plateau (a:=12) (e:=22) (u:=3) (n:=2)
        (by decide) (by decide) (by decide) (by decide) (by omega) h26 hp (by decide) h.at22
    by_cases h38 : b≤38
    · exact grid_on_closed_plateau (a:=12) (e:=28) (u:=3) (n:=5)
        (by decide) (by decide) (by decide) (by decide) (by omega) h38 hp (by decide) h.at28
    by_cases h60 : b≤60
    · exact twelve_even_three_middle (by omega) h60 hp
    by_cases h128 : b≤128
    · exact grid_on_closed_plateau (a:=12) (e:=62) (u:=3) (n:=33)
        (by decide) (by decide) (by decide) (by decide) (by omega) h128 hp (by decide) h.at62
    · exact SubmissionWave20.StableMatching.stable_seed (a:=12) (e:=130) (u:=3)
        (by decide) (by decide) (by decide) (by decide) (by decide) h.at130 (by omega) hp

/-- Widths 14 and 16 are already unconditional, with or without a
proof of the earlier literal width 12. -/
theorem twelve_even_three_matching_window {b : ℕ} (hb : 14≤b) (hB : b≤16) (hp : b%2=0) :
    GridSpan 12 b (b+3) (expected 12 b (b+3)) :=
  grid_on_closed_plateau (a:=12) (e:=14) (u:=3) (n:=1)
    (by decide) (by decide) (by decide) (by decide) hb hB hp
    (by decide) twelve_14_17

theorem twelve_even_three_exact_six :
    (∀ b, 12≤b → b%2=0 → GridSpan 12 b (b+3) (expected 12 b (b+3))) ↔
    (GridSpan 12 12 15 59 ∧ TwelveEvenThreeKeys) := by
  constructor
  · intro h
    have hf : GridSpan 12 12 15 59 := h 12 (by decide) (by decide)
    exact ⟨hf,(twelve_even_three_iff_of_seed hf).mp h⟩
  · rintro ⟨hf,hk⟩
    exact (twelve_even_three_iff_of_seed hf).mpr hk

#print axioms twelve_even_three_matching_window
#print axioms twelve_even_three_middle
#print axioms twelve_even_three_exact_six
end RectangularH3.SubmissionWave22
