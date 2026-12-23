import P45RankTopScope1059
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/PureNumericRoster1858.olean" ["RectangularH3.EarlyTransport46.PureNumericRoster1858.ha"]
namespace RectangularH3.Backwards107
open EarlyTransport46

theorem balanced_candidate_strict1059 : Strict 7 157346 157452 := by
  constructor <;> decide +kernel

theorem balanced_candidate_rank1059 : expected 7 157346 157452=550888 := by decide +kernel

theorem balanced_candidate_top1059 :
    157452=smallRankHigh0225 7 157346 (expected 7 157346 157452) := by decide +kernel

theorem balanced_candidate_no_000_1059 : ¬ finiteNegative387HitNext 7 157346 157452 := by
  unfold finiteNegative387HitNext
  decide +kernel

theorem balanced_candidate_no_020_1059 : ¬ allPencilSpareHit0243 7 157346 157452 := by
  unfold allPencilSpareHit0243 ShortPencil.Wide.Certified ShortPencil.Wide.Gate ShortPencil.Wide.slots
    Packet.Multi.Spare.Slice
  rw [balanced_candidate_rank1059]
  decide +kernel

theorem balanced_candidate_no_021_1059 : ¬ allBoundaryMatchingHit0702 7 157346 157452 := by
  unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers Boundary.Matching.Gate Boundary.Matching.maxOwners
  rw [balanced_candidate_rank1059]
  decide +kernel

theorem balanced_candidate_no_050_1059 : ¬ oddPencilActualHit2320 7 157346 157452 := by
  unfold oddPencilActualHit2320 ShortPencil.Wide.OddGate2320
  dsimp
  rw [balanced_candidate_rank1059]
  rintro (⟨_,h, _⟩|⟨_,h,_⟩|⟨_,_,t,u,ht,ho,ha,hm,hB,_⟩)
  · omega
  · omega
  · norm_num [L] at hB
    omega

theorem balanced_candidate_no_051_1059 : ¬ mixedPencilActualHit2342 7 157346 157452 := by
  unfold mixedPencilActualHit2342 ShortPencil.Wide.MixedThreeGate2342
  dsimp
  rw [balanced_candidate_rank1059]
  rintro (⟨_,_,h, _⟩|⟨_,_,h,_⟩|⟨_,_,_,t,u,ht,ho,ha,hm,hB,_⟩)
  · omega
  · omega
  · norm_num [L] at hB
    omega

theorem balanced_candidate_no_065_1059 : ¬ pureNumericRosterHit1858 7 157346 157452 := by
  rintro ⟨h⟩
  have hh := PureNumericRoster1858.ha h
  omega

end RectangularH3.Backwards107
