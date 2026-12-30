import FASelected1321FourthRankBandV2_2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteNarrow2039.FA1321FourthRankBand2039
noncomputable example : RankBandProof2039 PostDPFA2039 13 21 := fourthRankBandProof2039
noncomputable example : RankBandProof2039 PostDPFA2039 13 21 := lastRankBandProof2039
example : ∀ r : Nat, 193 ≤ r → r ≤ 206 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ := fourthRankBandCover2039
example : ∀ r : Nat, 208 ≤ r → r ≤ 209 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ := lastRankBandCover2039
#check @fourthBandCheck_true2039
#check @fourthRankBandProof2039
#check @fourthRankBandCover2039
#check @lastBandCheck_true2039
#check @lastRankBandProof2039
#check @lastRankBandCover2039
#print axioms fourthBandCheck_true2039
#print axioms fourthRankBandProof2039
#print axioms fourthRankBandCover2039
#print axioms lastBandCheck_true2039
#print axioms lastRankBandProof2039
#print axioms lastRankBandCover2039
