import TenRemainder25
import TenRosterExact23
import TwelveRosterExact23
import TwelveEvenSix23

/-! Formal equivalence at the original filtered rosters, before the
last literal witnesses are supplied. No new arithmetic computation. -/
namespace RectangularH3.SubmissionWave28
open SubmissionWave15 SubmissionWave16 SubmissionWave18 SubmissionWave19
  SubmissionWave21 SubmissionWave22 SubmissionWave23 SubmissionWave25

theorem ten_original_bridge28 :
    SeedList 10 residual10 ↔ SeedList 10 tenRoster25 := by
  refine ShortBands.residual_10_10_17_iff.trans (ten_two_exact.trans
    ((ShortPencil.Wide.seed_iff 10 remaining10).trans (ten_first_key.trans
      (ten_third_key.trans ?_))))
  rw [← ten_prior_is_wave21]
  exact ten_roster25

theorem twelve_original_bridge28 :
    SeedList 12 residual12 ↔ SeedList 12 after_12_12_3_6 := by
  refine (ShortPencil.Wide.seed_iff 12 residual12).trans
    (SubmissionWave22.twelve_third_key.trans ?_)
  rw [← twelve_prior_is_wave22]
  exact twelve_sixth_key

theorem ten_all_short_of_roster28 (need : SeedList 10 tenRoster25)
    {b c : ℕ} (hs : Strict 10 b c) (hc : c ≤ L 10 b) :
    GridSpan 10 b c (expected 10 b c) :=
  short10_filtered hs hc (fun v _ _ hm => ten_original_bridge28.mpr need v _ hm)

theorem twelve_all_short_of_roster28 (need : SeedList 12 after_12_12_3_6)
    {b c : ℕ} (hs : Strict 12 b c) (hc : c ≤ L 12 b) :
    GridSpan 12 b c (expected 12 b c) :=
  short12_filtered hs hc (fun v _ _ hm => twelve_original_bridge28.mpr need v _ hm)

#print axioms ten_original_bridge28
#print axioms twelve_original_bridge28
#print axioms ten_all_short_of_roster28
#print axioms twelve_all_short_of_roster28
end RectangularH3.SubmissionWave28
