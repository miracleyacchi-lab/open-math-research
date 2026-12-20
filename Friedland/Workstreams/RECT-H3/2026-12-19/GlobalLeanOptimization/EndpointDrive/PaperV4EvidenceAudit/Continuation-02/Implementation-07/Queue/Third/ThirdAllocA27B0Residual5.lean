import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA27B0Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (123, 1678, [(0,23,62), (1,24,62), (2,5,62), (3,10,60), (3,17,2), (4,3,2), (4,19,60), (5,12,46), (5,19,16), (6,1,17), (6,25,46), (7,15,59), (7,17,3), (8,1,3), (8,22,59), (9,3,59), (9,8,3), (10,1,6), (10,17,56), (11,1,6), (11,8,56), (12,2,46), (12,3,16), (13,4,46), (13,8,17), (14,1,44), (14,21,18), (15,0,33), (15,7,29), (16,14,33), (16,23,29), (17,5,31), (17,24,31), (18,2,2), (18,4,2), (18,6,7), (18,7,4), (18,9,2), (18,10,2), (18,11,3), (18,13,7), (18,20,7), (18,21,15), (18,23,2), (18,25,2), (18,26,7), (19,9,46), (19,10,16), (20,11,46), (20,15,17), (21,0,54), (21,12,2), (21,16,2), (21,18,2), (21,19,2), (22,0,62), (23,1,62), (24,1,62), (25,16,46), (25,17,16), (26,18,46), (26,22,17)])
]
theorem allocationsA27B0Residual5_checked :
    allocationsA27B0Residual5.all (fun x => decide (allocReceiptNext 27 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA27B0Residual5,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA27B0Residual5_checked
end RectangularH3.EarlyTransport46
