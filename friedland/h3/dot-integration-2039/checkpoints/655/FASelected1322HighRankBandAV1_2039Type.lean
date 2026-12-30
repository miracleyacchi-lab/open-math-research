import FASelected1322HighRankBandAV1_2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteNarrow2039.FA1322HighRankBandA2039
noncomputable example : RankBandProof2039 PostDPFA2039 13 22 := rankBandProof2039
example : ∀ r : Nat, 181 ≤ r → r ≤ 204 → ExactGridRowCover2039 PostDPFA2039 ⟨13,22,r⟩ := rankBandCover2039
#check @bandCheck_true2039
#check @rankBandProof2039
#check @rankBandCover2039
#print axioms bankSound2039
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
