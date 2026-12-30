import FASelected1322TwoLiteBandV1_2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteNarrow2039.FA1322TwoLiteBand2039
noncomputable example : RankBandProof2039 PostDPFA2039 13 22 := rankBandProof2039
example : ∀ r : Nat, 158 ≤ r → r ≤ 163 → ExactGridRowCover2039 PostDPFA2039 ⟨13,22,r⟩ := rankBandCover2039
#check @twoLite159_actual2039
#check @twoLite161_actual2039
#check @twoLite162_actual2039
#check @twoLiteSound2039
#check @bandCheck_true2039
#check @rankBandProof2039
#check @rankBandCover2039
#print axioms twoLite159_actual2039
#print axioms twoLite161_actual2039
#print axioms twoLite162_actual2039
#print axioms twoLiteSound2039
#print axioms bandCheck_true2039
#print axioms rankBandProof2039
#print axioms rankBandCover2039
