import FASelected1322InitialRankBandV1_2039
import FASelected1322OtherShiftRankBandV1_2039
import FASelected1322TwoLiteBandV1_2039
import FASelected1322ScalarRankBandV1_2039
import FASelected1322DirectDPRankBandV1_2039
import FASelected1322HighRankBandAV1_2039
import FASelected1322HighRankBandBV1_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1322AllBut2192039
open RectangularH3.DotFiniteCoverage2039
noncomputable def bands2039 : List (RankBandProof2039 PostDPFA2039 13 22) :=
  [FA1322InitialRankBand2039.rankBandProof2039,
   FA1322OtherShiftRankBand2039.rankBandProof2039,
   FA1322TwoLiteBand2039.rankBandProof2039,
   FA1322ScalarRankBand2039.rankBandProof2039,
   FA1322DirectDPRankBand2039.rankBandProof2039,
   FA1322HighRankBandA2039.rankBandProof2039,
   FA1322HighRankBandB2039.rankBandProof2039]
theorem bandMetadata2039 : rankBandMetadataCheck2039 bands2039 144 218=true := by decide +kernel
theorem allBut219Cover2039 : ∀ r : Nat, 144 ≤ r → r ≤ 218 → ExactGridRowCover2039 PostDPFA2039 ⟨13,22,r⟩ :=
  fun _ lo hi=>rankBandMetadata_sound2039 bands2039 bandMetadata2039 lo hi
theorem widthIff2192039 :
    Box193 (AtWidth2039 PostDPFA2039 13 22) ↔ ExactGridRowCover2039 PostDPFA2039 ⟨13,22,219⟩ := by
  constructor
  · intro whole h
    exact whole 13 22 219 ⟨h.1,rfl,rfl⟩ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  · intro last x y r restricted w q mixed one either any
    obtain ⟨h,hx,hy⟩:=restricted
    subst x
    subst y
    have bounds:=literalWindow_rankBandBounds2039 (rCap:=931) ((fa_width2039 h.1).2.2.2) w
    change 144≤r ∧ r≤219 at bounds
    by_cases e:r=219
    · subst r
      exact last ⟨h,w,q,mixed,one,either,any⟩
    · exact allBut219Cover2039 r bounds.1 (by omega) ⟨h,w,q,mixed,one,either,any⟩
#print axioms bandMetadata2039
#print axioms allBut219Cover2039
#print axioms widthIff2192039
end RectangularH3.DotFiniteNarrow2039.FA1322AllBut2192039
