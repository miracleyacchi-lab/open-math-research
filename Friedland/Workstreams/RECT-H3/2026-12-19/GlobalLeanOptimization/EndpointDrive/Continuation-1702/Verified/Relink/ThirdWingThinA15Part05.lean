import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_15_55_arr : List (ℕ × ℕ × ℕ) := [(0,10,28), (1,5,13), (1,6,2), (1,9,9), (1,12,4), (2,1,19), (2,4,5), (2,6,2), (2,10,2), (3,0,13), (3,12,15), (4,13,28), (5,11,28), (6,2,6), (6,4,3), (6,10,5), (6,12,9), (6,13,5), (7,2,17), (7,6,3), (7,9,6), (7,11,3), (8,5,19), (8,11,5), (8,13,4), (9,1,14), (9,4,5), (9,6,4), (9,8,5), (10,4,6), (10,7,22), (11,5,28), (12,6,20), (12,8,8), (13,1,3), (13,4,14), (13,5,5), (13,6,3), (13,12,3), (14,3,20), (14,9,9)]
private theorem wing_thin_15_55_receipt : allocReceiptNext 15 55 422 wing_thin_15_55_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_55_actual : GridSpan 15 55 71 (expected 15 55 71) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_55_receipt
#print axioms wing_thin_15_55_actual
private def wing_thin_15_56_arr : List (ℕ × ℕ × ℕ) := [(0,5,11), (0,6,6), (0,11,4), (0,12,5), (0,14,2), (1,8,5), (1,12,24), (2,0,19), (2,6,9), (3,5,16), (3,7,13), (4,7,22), (4,9,7), (5,2,16), (5,12,3), (5,13,9), (6,2,6), (6,8,2), (6,11,21), (7,1,28), (8,1,3), (8,3,9), (8,6,9), (8,11,5), (8,14,3), (9,0,29), (10,3,12), (10,12,16), (11,3,3), (11,13,26), (12,2,2), (12,8,26), (13,4,5), (13,10,24), (14,2,24), (14,5,5)]
private theorem wing_thin_15_56_receipt : allocReceiptNext 15 56 429 wing_thin_15_56_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_56_actual : GridSpan 15 56 72 (expected 15 56 72) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_56_receipt
#print axioms wing_thin_15_56_actual
private def wing_thin_15_57_arr : List (ℕ × ℕ × ℕ) := [(0,9,29), (1,9,13), (1,10,16), (2,5,29), (3,12,29), (4,6,2), (4,13,27), (5,4,2), (5,8,14), (5,13,13), (6,1,20), (6,4,3), (6,9,3), (6,11,3), (7,3,13), (7,6,11), (7,11,6), (8,3,13), (8,4,14), (8,12,2), (9,3,2), (9,11,27), (10,2,11), (10,5,16), (10,13,2), (11,0,25), (11,2,4), (12,4,2), (12,7,27), (13,2,8), (13,4,9), (13,6,9), (13,11,3), (14,1,7), (14,2,5), (14,10,13), (14,12,5)]
private theorem wing_thin_15_57_receipt : allocReceiptNext 15 57 437 wing_thin_15_57_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_57_actual : GridSpan 15 57 73 (expected 15 57 73) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_57_receipt
#print axioms wing_thin_15_57_actual
end RectangularH3.EarlyTransport46
