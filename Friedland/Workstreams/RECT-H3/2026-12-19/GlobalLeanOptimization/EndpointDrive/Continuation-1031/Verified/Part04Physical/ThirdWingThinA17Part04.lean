import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_55_arr : List (ℕ × ℕ × ℕ) := [(0,3,3), (0,7,7), (0,11,2), (0,14,6), (0,15,10), (1,14,28), (2,14,26), (2,15,2), (3,1,2), (3,12,26), (4,3,15), (4,7,5), (4,14,8), (5,1,9), (5,4,2), (5,7,2), (5,13,15), (6,4,28), (7,0,10), (7,1,5), (7,6,3), (7,13,10), (8,1,3), (8,2,7), (8,5,9), (8,6,7), (8,7,3), (9,11,28), (10,4,3), (10,12,25), (11,3,28), (12,0,9), (12,2,17), (12,9,2), (13,4,4), (13,5,14), (13,7,5), (13,9,3), (13,15,2), (14,1,4), (14,5,5), (14,6,17), (14,13,2), (15,1,3), (15,7,6), (15,10,19), (16,1,3), (16,2,4), (16,8,3), (16,9,3), (16,11,4), (16,15,12)]
private theorem wing_thin_17_55_receipt : allocReceiptNext 17 55 478 wing_thin_17_55_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_55_actual : GridSpan 17 55 73 (expected 17 55 73) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_55_receipt
#print axioms wing_thin_17_55_actual
private def wing_thin_17_56_arr : List (ℕ × ℕ × ℕ) := [(0,5,28), (1,14,29), (2,5,2), (2,12,8), (2,14,18), (3,7,9), (3,9,10), (3,11,7), (3,15,3), (4,12,28), (5,0,3), (5,2,19), (5,3,3), (5,4,4), (6,8,22), (6,13,2), (6,15,5), (7,13,28), (8,0,29), (9,1,18), (9,2,7), (9,8,3), (10,3,14), (10,7,11), (10,15,4), (11,1,6), (11,9,23), (12,0,12), (12,4,2), (12,15,14), (13,4,29), (14,10,6), (14,12,18), (14,16,4), (15,1,3), (15,2,4), (15,4,4), (15,6,3), (15,7,8), (15,9,7), (16,8,5), (16,10,24)]
private theorem wing_thin_17_56_receipt : allocReceiptNext 17 56 486 wing_thin_17_56_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_56_actual : GridSpan 17 56 74 (expected 17 56 74) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_56_receipt
#print axioms wing_thin_17_56_actual
private def wing_thin_17_57_arr : List (ℕ × ℕ × ℕ) := [(0,8,29), (1,7,9), (1,14,20), (2,6,17), (2,13,5), (2,15,7), (3,12,29), (4,1,23), (4,13,6), (5,14,29), (6,1,4), (6,3,6), (6,4,17), (6,5,2), (7,5,19), (7,6,7), (7,9,3), (8,1,5), (8,4,3), (8,6,3), (8,10,19), (9,3,16), (9,11,13), (10,12,21), (10,14,2), (10,15,6), (11,3,25), (11,9,2), (11,10,2), (12,1,2), (12,2,12), (12,7,13), (12,15,2), (13,2,2), (13,7,7), (13,11,20), (14,0,6), (14,7,3), (14,13,20), (15,0,3), (15,2,10), (15,4,8), (15,7,8), (16,2,3), (16,6,3), (16,9,3), (16,11,3), (16,13,6), (16,15,12)]
private theorem wing_thin_17_57_receipt : allocReceiptNext 17 57 495 wing_thin_17_57_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_57_actual : GridSpan 17 57 75 (expected 17 57 75) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_57_receipt
#print axioms wing_thin_17_57_actual
end RectangularH3.EarlyTransport46
