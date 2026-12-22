import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_14_58_arr : List (ℕ × ℕ × ℕ) := [(0,2,2), (0,6,25), (0,10,2), (1,5,18), (1,13,12), (2,0,2), (2,5,2), (2,7,25), (3,2,23), (3,11,4), (3,12,3), (4,0,22), (4,2,3), (4,6,3), (4,9,2), (5,1,2), (5,4,3), (5,8,24), (6,5,4), (6,9,3), (6,10,3), (6,11,3), (6,12,17), (7,5,10), (7,6,2), (7,9,18), (8,6,2), (8,13,27), (9,0,9), (9,5,3), (9,11,18), (10,3,15), (10,8,15), (11,1,29), (12,0,4), (12,3,11), (12,4,3), (12,5,4), (12,9,5), (12,10,3), (13,1,11), (13,3,4), (13,6,4), (13,8,11)]
private theorem wing_thin_14_58_receipt : allocReceiptNext 14 58 415 wing_thin_14_58_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_58_actual : GridSpan 14 58 73 (expected 14 58 73) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_58_receipt
#print axioms wing_thin_14_58_actual
private def wing_thin_14_59_arr : List (ℕ × ℕ × ℕ) := [(0,5,2), (0,6,28), (1,5,4), (1,7,23), (1,13,3), (2,7,30), (3,10,30), (4,0,16), (4,10,14), (5,1,3), (5,4,7), (5,11,20), (6,3,11), (6,12,20), (7,5,22), (7,11,4), (7,12,4), (8,4,30), (9,1,30), (10,8,30), (11,5,16), (11,8,14), (12,3,11), (12,9,19), (13,1,6), (13,2,22), (13,9,3)]
private theorem wing_thin_14_59_receipt : allocReceiptNext 14 59 422 wing_thin_14_59_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_59_actual : GridSpan 14 59 74 (expected 14 59 74) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_59_receipt
#print axioms wing_thin_14_59_actual
private def wing_thin_14_60_arr : List (ℕ × ℕ × ℕ) := [(0,6,30), (1,4,20), (1,7,3), (1,12,8), (2,7,25), (2,10,3), (2,12,2), (3,0,12), (3,2,19), (4,0,29), (4,3,2), (5,8,28), (5,13,2), (6,3,12), (6,5,3), (6,8,10), (6,12,6), (7,3,12), (7,5,12), (7,11,4), (7,12,3), (8,6,3), (8,10,7), (8,13,20), (9,5,7), (9,11,24), (10,6,3), (10,8,15), (10,12,13), (11,1,4), (11,5,20), (11,9,6), (12,1,3), (12,2,7), (12,8,4), (12,9,17), (13,1,29), (13,6,2)]
private theorem wing_thin_14_60_receipt : allocReceiptNext 14 60 429 wing_thin_14_60_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_60_actual : GridSpan 14 60 75 (expected 14 60 75) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_60_receipt
#print axioms wing_thin_14_60_actual
end RectangularH3.EarlyTransport46
