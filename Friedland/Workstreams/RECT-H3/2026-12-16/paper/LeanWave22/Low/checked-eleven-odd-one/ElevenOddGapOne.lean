import ClosedPlateau
import StableMatchingTails
import ShortSeed11_11_12FinalCached

/-!
At a=11, odd b, c=b+1, the widths 11 through 19 and 39 through
67 are unconditional. The remaining widths depend only on the seed
at their own plateau, not on any earlier unresolved seed.
-/
namespace RectangularH3.SubmissionWave22
open Boundary.Matching

private theorem eleven_13_14 : GridSpan 11 13 14 (expected 11 13 14) :=
  grid_of_cover ⟨by decide,by decide,by decide,by decide⟩
    (by unfold Covers Gate maxOwners L expected; decide)

private theorem eleven_15_16 : GridSpan 11 15 16 (expected 11 15 16) :=
  grid_of_cover ⟨by decide,by decide,by decide,by decide⟩
    (by unfold Covers Gate maxOwners L expected; decide)

private theorem eleven_39_40 : GridSpan 11 39 40 (expected 11 39 40) :=
  grid_of_cover ⟨by decide,by decide,by decide,by decide⟩
    (by unfold Covers Gate maxOwners L expected; decide)

theorem eleven_odd_one_initial {b : ℕ} (hb : 11≤b) (hB : b<21) (hp : b%2=1) :
    GridSpan 11 b (b+1) (expected 11 b (b+1)) := by
  rcases (show b=11 ∨ b=13 ∨ 15≤b by omega) with rfl|rfl|he
  · exact QuotientBinary.seed_11_11_12
  · exact eleven_13_14
  · exact grid_on_closed_plateau (a:=11) (e:=15) (u:=1) (n:=2)
      (by decide) (by decide) (by decide) (by decide) he (by omega) hp
      (by decide) eleven_15_16

theorem eleven_odd_one_middle {b : ℕ} (hb : 39≤b) (hB : b≤67) (hp : b%2=1) :
    GridSpan 11 b (b+1) (expected 11 b (b+1)) :=
  grid_on_closed_plateau (a:=11) (e:=39) (u:=1) (n:=14)
    (by decide) (by decide) (by decide) (by decide) hb hB hp (by decide) eleven_39_40

structure ElevenOddOneKeys : Prop where
  at21 : GridSpan 11 21 22 98
  at27 : GridSpan 11 27 28 130
  at69 : GridSpan 11 69 70 359
  at215 : GridSpan 11 215 216 1161

/-- Exact decomposition at the four remaining plateau starts. The
necessity holds by specialization to these widths; sufficiency uses
only the seed in the current interval. -/
theorem eleven_odd_one_iff :
    (∀ b, 11≤b → b%2=1 → GridSpan 11 b (b+1) (expected 11 b (b+1))) ↔
    ElevenOddOneKeys := by
  constructor
  · intro h
    exact ⟨h 21 (by decide) (by decide),h 27 (by decide) (by decide),
      h 69 (by decide) (by decide),h 215 (by decide) (by decide)⟩
  · intro h b hb hp
    by_cases h21 : b<21
    · exact eleven_odd_one_initial hb h21 hp
    by_cases h25 : b≤25
    · exact grid_on_closed_plateau (a:=11) (e:=21) (u:=1) (n:=2)
        (by decide) (by decide) (by decide) (by decide) (by omega) h25 hp (by decide) h.at21
    by_cases h37 : b≤37
    · exact grid_on_closed_plateau (a:=11) (e:=27) (u:=1) (n:=5)
        (by decide) (by decide) (by decide) (by decide) (by omega) h37 hp (by decide) h.at27
    by_cases h67 : b≤67
    · exact eleven_odd_one_middle (by omega) h67 hp
    by_cases h213 : b≤213
    · exact grid_on_closed_plateau (a:=11) (e:=69) (u:=1) (n:=72)
        (by decide) (by decide) (by decide) (by decide) (by omega) h213 hp (by decide) h.at69
    · exact SubmissionWave20.StableMatching.stable_seed (a:=11) (e:=215) (u:=1)
        (by decide) (by decide) (by decide) (by decide) (by decide) h.at215 (by omega) hp

#print axioms eleven_odd_one_initial
#print axioms eleven_odd_one_middle
#print axioms eleven_odd_one_iff
end RectangularH3.SubmissionWave22
