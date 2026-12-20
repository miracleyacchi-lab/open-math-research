import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA29B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (141, 2063, [(0,23,71), (1,24,71), (2,25,71), (3,26,71), (4,6,71), (5,10,71), (6,13,54), (6,20,17), (7,1,18), (7,27,54), (8,17,71), (9,20,71), (10,3,71), (11,19,71), (12,1,71), (13,2,54), (13,3,17), (14,4,54), (14,5,18), (15,5,71), (16,12,71), (17,0,31), (17,22,40), (18,8,40), (18,15,31), (19,23,38), (19,24,33), (20,9,54), (20,10,17), (21,11,54), (21,12,18), (22,25,38), (22,26,33), (23,6,38), (23,7,12), (23,14,12), (23,21,9), (24,0,9), (24,1,2), (24,2,2), (24,3,4), (24,4,2), (24,5,2), (24,9,3), (24,10,4), (24,12,2), (24,15,9), (24,17,4), (24,19,2), (24,20,4), (24,21,3), (24,26,5), (24,27,2), (24,28,12), (25,0,58), (25,11,2), (25,13,2), (25,16,2), (25,18,2), (25,24,5), (26,1,71), (27,16,54), (27,17,17), (28,18,54), (28,19,18)])
]
theorem allocationsA29B0Residual1_checked :
    allocationsA29B0Residual1.all (fun x => decide (allocReceiptNext 29 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA29B0Residual1,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA29B0Residual1_checked
end RectangularH3.EarlyTransport46
