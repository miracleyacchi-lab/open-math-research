import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA27B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (119, 1624, [(0,23,60), (1,24,60), (2,5,60), (3,10,57), (3,17,3), (4,3,3), (4,19,57), (5,12,44), (5,19,16), (6,1,17), (6,25,44), (7,15,55), (7,22,5), (8,1,55), (8,17,5), (9,3,5), (9,8,55), (10,17,10), (10,22,50), (11,3,49), (11,17,11), (12,2,44), (12,3,16), (13,4,44), (13,8,17), (14,0,29), (14,21,31), (15,7,31), (15,14,29), (16,5,2), (16,23,29), (16,24,29), (17,0,2), (17,2,2), (17,4,2), (17,5,27), (17,6,5), (17,9,3), (17,13,5), (17,14,2), (17,20,5), (17,25,2), (17,26,5), (18,1,26), (18,11,2), (18,12,2), (18,16,2), (18,17,28), (19,9,44), (19,10,16), (20,11,44), (20,15,17), (21,0,58), (21,18,2), (22,0,60), (23,2,60), (24,2,60), (25,16,44), (25,17,16), (26,18,44), (26,22,17)])
]
theorem allocationsA27B0Residual1_checked :
    allocationsA27B0Residual1.all (fun x => decide (allocReceiptNext 27 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA27B0Residual1,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA27B0Residual1_checked
end RectangularH3.EarlyTransport46
