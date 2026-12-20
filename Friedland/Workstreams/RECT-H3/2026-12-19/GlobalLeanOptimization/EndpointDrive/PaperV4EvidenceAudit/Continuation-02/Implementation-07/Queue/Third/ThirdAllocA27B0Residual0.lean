import ThirdNumericAllocationPilotNext
import Mathlib.Tactic.FinCases

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA27B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (118, 1610, [(0,24,59), (1,9,60), (2,17,59), (3,0,51), (3,2,9), (4,6,60), (5,11,59), (6,5,51), (6,8,9), (7,14,60), (8,19,59), (9,22,60), (10,25,59), (11,10,51), (11,13,9), (12,1,60), (13,3,59), (14,16,51), (14,18,9), (15,8,12), (15,18,48), (16,8,36), (16,24,23), (17,4,6), (17,20,18), (17,23,18), (17,26,18), (18,7,18), (18,12,18), (18,15,18), (18,25,5), (19,21,51), (19,24,9), (20,3,16), (20,11,16), (20,17,16), (20,19,12), (21,1,15), (21,6,15), (21,9,15), (21,14,14), (22,2,42), (22,8,18), (23,0,16), (23,4,12), (23,14,2), (23,19,4), (23,22,15), (23,25,11), (24,0,59), (25,13,42), (25,18,18), (26,1,58), (26,24,2)])
]
theorem allocationsA27B0Residual0_checked :
    allocationsA27B0Residual0.all (fun x => decide (allocReceiptNext 27 x.1 x.2.1 x.2.2))
    = true := by
  simp only [allocationsA27B0Residual0,List.all_cons,List.all_nil,Bool.and_true]
  apply decide_eq_true
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

#print axioms allocationsA27B0Residual0_checked
end RectangularH3.EarlyTransport46
