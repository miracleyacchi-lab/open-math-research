import FASelected1321FirstRankBand2039
open RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteNarrow2039.FA1321FirstRankBand2039
example : RankBandProof2039 PostDPFA2039 13 21 := firstRankBandProof2039
example : ∀ r, 137≤r → r≤158 → ExactGridRowCover2039 PostDPFA2039 ⟨13,21,r⟩ :=
  firstRankBandCover2039
#check @firstBandCheck_true2039
#check @firstRankBandProof2039
#check @firstRankBandCover2039
#print axioms firstBandCheck_true2039
#print axioms firstRankBandProof2039
#print axioms firstRankBandCover2039
