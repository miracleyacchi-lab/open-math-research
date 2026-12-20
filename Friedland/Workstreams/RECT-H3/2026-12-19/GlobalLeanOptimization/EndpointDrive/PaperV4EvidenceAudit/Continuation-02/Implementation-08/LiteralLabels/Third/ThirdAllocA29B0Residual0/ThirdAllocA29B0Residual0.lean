import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA29B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (139, 2034, [(0,23,70), (1,24,70), (2,25,70), (3,26,70), (4,6,70), (5,10,70), (6,13,53), (6,20,17), (7,1,18), (7,27,53), (8,17,70), (9,20,70), (10,3,70), (11,19,70), (12,1,70), (13,2,53), (13,3,17), (14,4,53), (14,5,18), (15,5,70), (16,12,70), (17,0,31), (17,22,39), (18,8,39), (18,15,31), (19,23,37), (19,24,33), (20,9,53), (20,10,17), (21,11,53), (21,12,18), (22,25,37), (22,26,33), (23,6,37), (23,7,11), (23,14,11), (23,21,11), (24,0,11), (24,1,2), (24,2,2), (24,3,3), (24,4,2), (24,5,2), (24,9,2), (24,10,3), (24,11,2), (24,12,2), (24,13,2), (24,15,8), (24,16,2), (24,17,3), (24,18,2), (24,19,2), (24,20,3), (24,26,4), (24,27,2), (24,28,11), (25,0,66), (25,24,4), (26,1,70), (27,16,53), (27,17,17), (28,18,53), (28,19,18)])
]
theorem allocationsA29B0Residual0_checked :
    allocationsA29B0Residual0.all (fun x => decide (allocReceiptNext 29 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA29B0Residual0,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA29B0Residual0_checked
end RectangularH3.EarlyTransport46
