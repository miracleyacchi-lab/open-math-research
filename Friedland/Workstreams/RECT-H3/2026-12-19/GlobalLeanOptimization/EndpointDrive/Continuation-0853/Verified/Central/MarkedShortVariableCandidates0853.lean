import AllMarkedShortArithmeticGrid0812
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46
theorem all_marked_short_13_20_53_hit0853 : allMarkedShortHit0812 13 20 53 := by
  unfold allMarkedShortHit0812
  refine ⟨by decide,2,finCycle (2 : Fin 13),![7,1,9,9,3,12,9,3,12,9,17,11,1],![125,106,123,125,126,116,125,128,112,125,128,112,106],![0,19,4,0,1,10,0,0,13,0,0,13,20],?_⟩
  decide +kernel

theorem grid_13_20_53_all_marked_short0853 : GridSpan 13 20 53 165 :=
  grid_of_all_marked_short_hit0812 all_marked_short_13_20_53_hit0853

#print axioms all_marked_short_13_20_53_hit0853
#print axioms grid_13_20_53_all_marked_short0853
theorem all_marked_short_13_20_54_hit0853 : allMarkedShortHit0812 13 20 54 := by
  unfold allMarkedShortHit0812
  refine ⟨by decide,2,finCycle (2 : Fin 13),![1,17,4,7,9,17,4,7,9,17,17,4,1],![125,121,123,122,125,128,125,113,125,128,125,113,104],![0,6,4,6,0,0,2,14,0,0,2,14,22],?_⟩
  decide +kernel

theorem grid_13_20_54_all_marked_short0853 : GridSpan 13 20 54 166 :=
  grid_of_all_marked_short_hit0812 all_marked_short_13_20_54_hit0853

#print axioms all_marked_short_13_20_54_hit0853
#print axioms grid_13_20_54_all_marked_short0853
end RectangularH3.Backwards107
