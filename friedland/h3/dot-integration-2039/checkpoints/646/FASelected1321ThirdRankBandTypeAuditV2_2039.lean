import FASelected1321ThirdRankBandV1_2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteNarrow2039.FA1321ThirdRankBand2039
noncomputable example : RankBandProof2039 PostDPFA2039 13 21 := thirdRankBandProof2039
example : ∀ r : Nat, 177 ≤ r → r ≤ 191 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ := thirdRankBandCover2039
#check @thirdBandCheck_true2039
#check @thirdRankBandProof2039
#check @thirdRankBandCover2039
#print axioms thirdBandCheck_true2039
#print axioms thirdRankBandProof2039
#print axioms thirdRankBandCover2039
