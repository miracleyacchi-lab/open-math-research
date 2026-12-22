import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA27B0Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (122, 1664, [(0,24,61), (1,9,62), (2,17,61), (3,0,53), (3,2,9), (4,6,62), (5,11,61), (6,5,53), (6,8,9), (7,14,62), (8,19,61), (9,22,62), (10,25,61), (11,10,53), (11,13,9), (12,1,62), (13,3,61), (14,16,53), (14,18,9), (15,8,10), (15,18,52), (16,8,42), (16,24,19), (17,4,2), (17,20,20), (17,23,20), (17,26,20), (18,7,20), (18,12,20), (18,15,19), (18,25,2), (19,21,53), (19,24,9), (20,3,18), (20,4,18), (20,11,18), (20,17,8), (21,1,17), (21,6,17), (21,9,9), (21,19,18), (22,2,44), (22,8,18), (23,9,2), (23,14,17), (23,17,10), (23,22,17), (23,25,16), (24,0,53), (24,9,6), (24,15,2), (25,13,44), (25,18,18), (26,1,54), (26,24,8)])
]
theorem allocationsA27B0Residual4_checked :
    allocationsA27B0Residual4.all (fun x => decide (allocReceiptNext 27 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA27B0Residual4,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA27B0Residual4_checked
end RectangularH3.EarlyTransport46
