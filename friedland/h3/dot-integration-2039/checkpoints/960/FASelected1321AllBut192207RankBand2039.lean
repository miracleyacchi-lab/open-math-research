import FASelected1321FirstRankBand2039
import FASelected1321SecondRankBand2039
import FASelected1321ThirdRankBandV1_2039
import FASelected1321FourthRankBandV2_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.FA1321AllBut1922072039
open RectangularH3.DotFiniteCoverage2039
noncomputable def lowBands2039 : List (RankBandProof2039 PostDPFA2039 13 21) :=
  [FA1321FirstRankBand2039.firstRankBandProof2039,
   FA1321SecondRankBand2039.secondRankBandProof2039,
   FA1321ThirdRankBand2039.thirdRankBandProof2039]
theorem lowMetadata2039 : rankBandMetadataCheck2039 lowBands2039 137 191=true := by decide +kernel
theorem lowCover2039 : ∀ r : Nat, 137 ≤ r → r ≤ 191 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ :=
  fun _ lo hi=>rankBandMetadata_sound2039 lowBands2039 lowMetadata2039 lo hi
theorem widthIff1922072039 :
    Box193 (AtWidth2039 PostDPFA2039 13 21) ↔
      (ExactGridRowCover2039 PostDPFA2039 ⟨13,21,192⟩ ∧ ExactGridRowCover2039 PostDPFA2039 ⟨13,21,207⟩) := by
  constructor
  · intro whole
    constructor
    · intro h
      exact whole 13 21 192 ⟨h.1,rfl,rfl⟩ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
    · intro h
      exact whole 13 21 207 ⟨h.1,rfl,rfl⟩ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  · intro last x y r restricted w q mixed one either any
    obtain ⟨h,hx,hy⟩:=restricted
    subst x
    subst y
    have bounds:=literalWindow_rankBandBounds2039 (rCap:=931) ((fa_width2039 h.1).2.2.2) w
    change 137≤r ∧ r≤209 at bounds
    by_cases e1:r=192
    · subst r
      exact last.1 ⟨h,w,q,mixed,one,either,any⟩
    by_cases e2:r=207
    · subst r
      exact last.2 ⟨h,w,q,mixed,one,either,any⟩
    by_cases e3:r≤191
    · exact lowCover2039 r bounds.1 e3 ⟨h,w,q,mixed,one,either,any⟩
    by_cases e4:r≤206
    · exact FA1321FourthRankBand2039.fourthRankBandCover2039 r (by omega) e4 ⟨h,w,q,mixed,one,either,any⟩
    · exact FA1321FourthRankBand2039.lastRankBandCover2039 r (by omega) bounds.2 ⟨h,w,q,mixed,one,either,any⟩
#print axioms lowMetadata2039
#print axioms lowCover2039
#print axioms widthIff1922072039
end RectangularH3.DotFiniteNarrow2039.FA1321AllBut1922072039
