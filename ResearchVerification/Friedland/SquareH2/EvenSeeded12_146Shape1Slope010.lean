import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope1_chunk10 (j : Fin 8) :
    slopeCondition1 (ReducedIndexChunks.index (by decide : 0 < 146) (10 : Fin 19) j) := by
  unfold slopeCondition1
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope1_chunk11 (j : Fin 8) :
    slopeCondition1 (ReducedIndexChunks.index (by decide : 0 < 146) (11 : Fin 19) j) := by
  unfold slopeCondition1
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope1_chunk12 (j : Fin 8) :
    slopeCondition1 (ReducedIndexChunks.index (by decide : 0 < 146) (12 : Fin 19) j) := by
  unfold slopeCondition1
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope1_chunk13 (j : Fin 8) :
    slopeCondition1 (ReducedIndexChunks.index (by decide : 0 < 146) (13 : Fin 19) j) := by
  unfold slopeCondition1
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope1_chunk14 (j : Fin 8) :
    slopeCondition1 (ReducedIndexChunks.index (by decide : 0 < 146) (14 : Fin 19) j) := by
  unfold slopeCondition1
  fin_cases j <;> decide +kernel
#print axioms slope1_chunk10
#print axioms slope1_chunk11
#print axioms slope1_chunk12
#print axioms slope1_chunk13
#print axioms slope1_chunk14

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
