import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA27B0Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (121, 1651, [(0,23,61), (1,24,61), (2,5,61), (3,10,59), (3,17,2), (4,3,2), (4,19,59), (5,12,45), (5,19,16), (6,1,17), (6,25,45), (7,15,57), (7,17,4), (8,1,4), (8,22,57), (9,3,57), (9,8,4), (10,1,8), (10,17,53), (11,1,8), (11,8,53), (12,2,45), (12,3,16), (13,4,45), (13,8,17), (14,1,37), (14,21,24), (15,0,32), (15,7,29), (16,14,32), (16,23,29), (17,5,29), (17,21,2), (17,24,30), (18,0,10), (18,2,2), (18,4,2), (18,5,2), (18,6,6), (18,7,3), (18,9,2), (18,11,2), (18,12,2), (18,13,6), (18,16,2), (18,20,6), (18,21,6), (18,23,2), (18,25,2), (18,26,6), (19,9,45), (19,10,16), (20,11,45), (20,15,17), (21,0,59), (21,18,2), (22,1,61), (23,1,61), (24,1,61), (25,16,45), (25,17,16), (26,18,45), (26,22,17)])
]
theorem allocationsA27B0Residual3_checked :
    allocationsA27B0Residual3.all (fun x => decide (allocReceiptNext 27 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA27B0Residual3,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA27B0Residual3_checked
end RectangularH3.EarlyTransport46
