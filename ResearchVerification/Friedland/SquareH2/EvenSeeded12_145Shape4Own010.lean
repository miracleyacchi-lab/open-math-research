import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows4_chunk10 (j : Fin 8) :
    ownRowsCondition4 (ReducedIndexChunks.index (by decide : 0 < 145) (10 : Fin 19) j) := by
  unfold ownRowsCondition4
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows4_chunk11 (j : Fin 8) :
    ownRowsCondition4 (ReducedIndexChunks.index (by decide : 0 < 145) (11 : Fin 19) j) := by
  unfold ownRowsCondition4
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows4_chunk12 (j : Fin 8) :
    ownRowsCondition4 (ReducedIndexChunks.index (by decide : 0 < 145) (12 : Fin 19) j) := by
  unfold ownRowsCondition4
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows4_chunk13 (j : Fin 8) :
    ownRowsCondition4 (ReducedIndexChunks.index (by decide : 0 < 145) (13 : Fin 19) j) := by
  unfold ownRowsCondition4
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows4_chunk14 (j : Fin 8) :
    ownRowsCondition4 (ReducedIndexChunks.index (by decide : 0 < 145) (14 : Fin 19) j) := by
  unfold ownRowsCondition4
  fin_cases j <;> decide +kernel
#print axioms ownRows4_chunk10
#print axioms ownRows4_chunk11
#print axioms ownRows4_chunk12
#print axioms ownRows4_chunk13
#print axioms ownRows4_chunk14

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
