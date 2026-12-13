import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape2Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope2_chunk0 (j : Fin 8) :
    slopeCondition2 (ReducedIndexChunks.index (by decide : 0 < 145) (0 : Fin 19) j) := by
  unfold slopeCondition2
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope2_chunk1 (j : Fin 8) :
    slopeCondition2 (ReducedIndexChunks.index (by decide : 0 < 145) (1 : Fin 19) j) := by
  unfold slopeCondition2
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope2_chunk2 (j : Fin 8) :
    slopeCondition2 (ReducedIndexChunks.index (by decide : 0 < 145) (2 : Fin 19) j) := by
  unfold slopeCondition2
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope2_chunk3 (j : Fin 8) :
    slopeCondition2 (ReducedIndexChunks.index (by decide : 0 < 145) (3 : Fin 19) j) := by
  unfold slopeCondition2
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope2_chunk4 (j : Fin 8) :
    slopeCondition2 (ReducedIndexChunks.index (by decide : 0 < 145) (4 : Fin 19) j) := by
  unfold slopeCondition2
  fin_cases j <;> decide +kernel
#print axioms slope2_chunk0
#print axioms slope2_chunk1
#print axioms slope2_chunk2
#print axioms slope2_chunk3
#print axioms slope2_chunk4

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
