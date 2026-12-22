import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_14_55_arr : List (ℕ × ℕ × ℕ) := [(0,6,4), (0,8,24), (1,5,15), (1,13,13), (2,1,4), (2,7,24), (3,10,26), (3,12,2), (4,0,26), (4,7,2), (5,1,4), (5,10,6), (5,11,12), (5,12,6), (6,3,13), (6,5,3), (6,12,13), (7,5,26), (7,10,2), (8,3,2), (8,4,26), (9,1,24), (9,4,4), (10,3,26), (10,4,2), (11,5,12), (11,8,16), (12,1,5), (12,9,15), (12,11,8), (13,2,20), (13,4,4), (13,9,5)]
private theorem wing_thin_14_55_receipt : allocReceiptNext 14 55 394 wing_thin_14_55_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_55_actual : GridSpan 14 55 70 (expected 14 55 70) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_55_receipt
#print axioms wing_thin_14_55_actual
private def wing_thin_14_56_arr : List (ℕ × ℕ × ℕ) := [(0,4,4), (0,9,22), (0,12,2), (1,5,13), (1,6,3), (1,7,2), (1,9,6), (1,13,5), (2,11,28), (3,0,5), (3,2,24), (4,0,29), (5,8,14), (5,10,14), (6,1,3), (6,3,14), (6,12,12), (7,0,9), (7,12,9), (7,13,11), (8,1,26), (8,7,2), (9,4,11), (9,7,5), (9,8,3), (9,11,10), (10,8,29), (11,3,6), (11,7,20), (11,13,2), (12,5,10), (12,6,16), (12,9,3), (13,1,14), (13,5,15)]
private theorem wing_thin_14_56_receipt : allocReceiptNext 14 56 401 wing_thin_14_56_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_56_actual : GridSpan 14 56 71 (expected 14 56 71) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_56_receipt
#print axioms wing_thin_14_56_actual
private def wing_thin_14_57_arr : List (ℕ × ℕ × ℕ) := [(0,6,29), (1,5,4), (1,7,23), (1,13,2), (2,7,29), (3,10,29), (4,0,19), (4,10,10), (5,1,3), (5,4,7), (5,11,19), (6,3,9), (6,12,21), (7,5,22), (7,10,3), (7,11,4), (8,4,29), (9,1,29), (10,8,29), (11,5,16), (11,8,13), (12,3,12), (12,9,17), (13,1,5), (13,2,21), (13,9,4)]
private theorem wing_thin_14_57_receipt : allocReceiptNext 14 57 408 wing_thin_14_57_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_57_actual : GridSpan 14 57 72 (expected 14 57 72) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_57_receipt
#print axioms wing_thin_14_57_actual
end RectangularH3.EarlyTransport46
