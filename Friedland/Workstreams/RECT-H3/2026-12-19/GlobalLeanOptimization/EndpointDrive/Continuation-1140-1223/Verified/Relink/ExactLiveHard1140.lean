import P46RankTopScope1059
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/PureNumericRoster1858.olean" ["RectangularH3.EarlyTransport46.PureNumericRoster1858.ha"]
namespace RectangularH3.Backwards107
open EarlyTransport46

theorem exact_candidate_strict1140 : Strict 7 93312 93418 := by
  constructor <;> decide +kernel

theorem exact_candidate_rank1140 : expected 7 93312 93418=326769 := by decide +kernel

theorem exact_candidate_top1140 :
    93418=smallRankHigh0225 7 93312 (expected 7 93312 93418) := by decide +kernel

theorem exact_candidate_no_000_1140 : ¬ finiteNegative387HitNext 7 93312 93418 := by
  unfold finiteNegative387HitNext
  decide +kernel

theorem exact_candidate_no_020_1140 : ¬ allPencilSpareHit0243 7 93312 93418 := by
  unfold allPencilSpareHit0243 ShortPencil.Wide.Certified ShortPencil.Wide.Gate ShortPencil.Wide.slots
    Packet.Multi.Spare.Slice
  rw [exact_candidate_rank1140]
  decide +kernel

theorem exact_candidate_no_021_1140 : ¬ allBoundaryMatchingHit0702 7 93312 93418 := by
  unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers Boundary.Matching.Gate Boundary.Matching.maxOwners
  rw [exact_candidate_rank1140]
  decide +kernel

theorem exact_candidate_no_050_1140 : ¬ oddPencilActualHit2320 7 93312 93418 := by
  unfold oddPencilActualHit2320 ShortPencil.Wide.OddGate2320
  dsimp
  rw [exact_candidate_rank1140]
  rintro (⟨_,h, _⟩|⟨_,h,_⟩|⟨_,_,t,u,ht,ho,ha,hm,hB,_⟩)
  · omega
  · omega
  · norm_num [L] at hB
    omega

theorem exact_candidate_no_051_1140 : ¬ mixedPencilActualHit2342 7 93312 93418 := by
  unfold mixedPencilActualHit2342 ShortPencil.Wide.MixedThreeGate2342
  dsimp
  rw [exact_candidate_rank1140]
  rintro (⟨_,_,h, _⟩|⟨_,_,h,_⟩|⟨_,_,_,t,u,ht,ho,ha,hm,hB,_⟩)
  · omega
  · omega
  · norm_num [L] at hB
    omega

theorem exact_candidate_no_065_1140 : ¬ pureNumericRosterHit1858 7 93312 93418 := by
  rintro ⟨h⟩
  have hh := PureNumericRoster1858.ha h
  omega

end RectangularH3.Backwards107
