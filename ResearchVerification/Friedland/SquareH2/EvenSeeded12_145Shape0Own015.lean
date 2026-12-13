import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape0Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk15 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 145) (15 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk16 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 145) (16 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk17 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 145) (17 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk18 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 145) (18 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel
#print axioms ownRows0_chunk15
#print axioms ownRows0_chunk16
#print axioms ownRows0_chunk17
#print axioms ownRows0_chunk18

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
