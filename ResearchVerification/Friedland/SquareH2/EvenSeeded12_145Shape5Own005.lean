import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows5_chunk5 (j : Fin 8) :
    ownRowsCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (5 : Fin 19) j) := by
  unfold ownRowsCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows5_chunk6 (j : Fin 8) :
    ownRowsCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (6 : Fin 19) j) := by
  unfold ownRowsCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows5_chunk7 (j : Fin 8) :
    ownRowsCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (7 : Fin 19) j) := by
  unfold ownRowsCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows5_chunk8 (j : Fin 8) :
    ownRowsCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (8 : Fin 19) j) := by
  unfold ownRowsCondition5
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows5_chunk9 (j : Fin 8) :
    ownRowsCondition5 (ReducedIndexChunks.index (by decide : 0 < 145) (9 : Fin 19) j) := by
  unfold ownRowsCondition5
  fin_cases j <;> decide +kernel
#print axioms ownRows5_chunk5
#print axioms ownRows5_chunk6
#print axioms ownRows5_chunk7
#print axioms ownRows5_chunk8
#print axioms ownRows5_chunk9

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
