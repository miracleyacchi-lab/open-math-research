import FASelected1320HighRankBandBV1_2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteNarrow2039.FA1320HighRankBandB2039
noncomputable example : RankBandProof2039 PostDPFA2039 13 20 := rankBandProof2039
example : ∀ r : Nat, 185 ≤ r → r ≤ 196 → ExactGridRowCover2039 PostDPFA2039 ⟨13,20,r⟩ := rankBandCover2039
#check @bandCheck_true2039
#check @rankBandProof2039
#check @rankBandCover2039
#print axioms bankSound2039
#print axioms ridgeSound2039
#print axioms fcSound2039
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
