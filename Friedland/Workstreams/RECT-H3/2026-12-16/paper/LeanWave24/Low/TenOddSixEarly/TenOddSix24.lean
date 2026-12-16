import ClosedPlateau
import StableMatchingTails
import ShortSeed10_11_17FinalCached

namespace RectangularH3.SubmissionWave24
open SubmissionWave22

theorem ten_odd_six_initial {b : ℕ} (hb : 11≤b) (hB : b≤27) (hp : b%2=1) :
    GridSpan 10 b (b+6) (expected 10 b (b+6)) :=
  grid_on_closed_plateau (a:=10) (e:=11) (u:=6) (n:=8)
    (by decide) (by decide) (by decide) (by decide) hb hB hp
    (by decide) QuotientBinary.seed_10_11_17

/-- Only the last plateau's actual seed remains. -/
theorem ten_odd_six_iff :
    (∀ b, 10≤b → b%2=1 → GridSpan 10 b (b+6) (expected 10 b (b+6))) ↔
    GridSpan 10 29 35 141 := by
  constructor
  · intro h; exact h 29 (by decide) (by decide)
  · intro seed b hb hp
    by_cases h : b≤27
    · exact ten_odd_six_initial (by omega) h hp
    · exact SubmissionWave20.StableMatching.stable_seed (a:=10) (e:=29) (u:=6)
        (by decide) (by decide) (by decide) (by decide) (by decide) seed (by omega) hp

#print axioms ten_odd_six_initial
#print axioms ten_odd_six_iff
end RectangularH3.SubmissionWave24
