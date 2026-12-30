import FinitePostDPRankBandProof2039
import FBFAFormerOldPrefix2039
import FinitePostDPGridPaidChecksOr2039
import FASelected1322Direct174175PaidV1_2039
import FASelected1322Direct177180PaidV1_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1322DirectDPRankBand2039
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def dpLookup2039 : ExecutableDPWitness2039 := fun x=>
  if x.a=13 ∧ x.b=22 then
    match x.r with
    | 178 => some (2,5444528255328732485659582619125398110216)
    | 179 => some (2,5340277319003070364166086410629058560)
    | _ => none
  else none
noncomputable def paid2039 : List (GridPaidSoundChecker2039 PostDPFA2039) := [FA1322Direct1741752039.paidRecord2039,FA1322Direct1771802039.paidRecord2039]
theorem bandCheck_true2039 : rankBandCheck2039 oldArithmeticNumeric2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 paid2039) dpLookup2039 13 22 174 180=true := by decide +kernel
noncomputable def rankBandProof2039 : RankBandProof2039 PostDPFA2039 13 22 := rankBandProofA2039 (formerOldCheckA2039 []) (gridPaidChecksOr2039 paid2039) dpLookup2039 13 22 174 180 (formerOldCheckA_sound2039 []) (gridPaidChecksOr_sound2039 paid2039) bandCheck_true2039
theorem rankBandCover2039 : ∀ r : Nat, 174 ≤ r → r ≤ 180 → ExactGridRowCover2039 PostDPFA2039 ⟨13,22,r⟩ := rankBandProof2039.cover
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
end RectangularH3.DotFiniteNarrow2039.FA1322DirectDPRankBand2039
