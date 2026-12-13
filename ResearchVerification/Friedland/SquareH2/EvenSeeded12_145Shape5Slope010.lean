import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope5_chunk10 (j : Fin 8) :
    slopeCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (10 : Fin 19) j) := by
  unfold slopeCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope5_chunk11 (j : Fin 8) :
    slopeCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (11 : Fin 19) j) := by
  unfold slopeCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope5_chunk12 (j : Fin 8) :
    slopeCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (12 : Fin 19) j) := by
  unfold slopeCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope5_chunk13 (j : Fin 8) :
    slopeCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (13 : Fin 19) j) := by
  unfold slopeCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope5_chunk14 (j : Fin 8) :
    slopeCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (14 : Fin 19) j) := by
  unfold slopeCondition5
  fin_cases j <;> decide +kernel
#print axioms slope5_chunk10
#print axioms slope5_chunk11
#print axioms slope5_chunk12
#print axioms slope5_chunk13
#print axioms slope5_chunk14

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
