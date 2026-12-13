import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk0 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 146) (0 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk1 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 146) (1 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk2 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 146) (2 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk3 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 146) (3 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ownRows0_chunk4 (j : Fin 8) :
    ownRowsCondition0 (ReducedIndexChunks.index (by decide : 0 < 146) (4 : Fin 19) j) := by
  unfold ownRowsCondition0
  fin_cases j <;> decide +kernel
#print axioms ownRows0_chunk0
#print axioms ownRows0_chunk1
#print axioms ownRows0_chunk2
#print axioms ownRows0_chunk3
#print axioms ownRows0_chunk4

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
