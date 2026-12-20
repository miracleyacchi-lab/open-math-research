import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA27B0Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (120, 1637, [(0,24,60), (1,9,61), (2,17,60), (3,0,52), (3,2,9), (4,6,61), (5,11,60), (6,5,52), (6,8,9), (7,14,61), (8,19,60), (9,22,61), (10,25,60), (11,10,52), (11,13,9), (12,1,61), (13,3,60), (14,16,52), (14,18,9), (15,8,11), (15,18,50), (16,8,39), (16,24,21), (17,4,4), (17,20,19), (17,23,19), (17,26,19), (18,7,19), (18,12,19), (18,15,19), (18,25,3), (19,21,52), (19,24,9), (20,3,17), (20,11,17), (20,17,17), (20,19,10), (21,1,16), (21,6,16), (21,9,16), (21,14,12), (22,2,43), (22,8,18), (23,4,20), (23,14,4), (23,19,7), (23,22,16), (23,25,14), (24,0,60), (25,13,43), (25,18,18), (26,1,56), (26,24,5)])
]
theorem allocationsA27B0Residual2_checked :
    allocationsA27B0Residual2.all (fun x => decide (allocReceiptNext 27 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA27B0Residual2,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA27B0Residual2_checked
end RectangularH3.EarlyTransport46
