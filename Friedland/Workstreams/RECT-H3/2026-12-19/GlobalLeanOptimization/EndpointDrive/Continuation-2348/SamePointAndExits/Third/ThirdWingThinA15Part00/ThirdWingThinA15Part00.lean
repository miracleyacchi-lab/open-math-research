import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_15_39_arr : List (ℕ × ℕ × ℕ) := [(0,3,2), (0,5,8), (0,13,10), (1,6,20), (2,5,6), (2,8,12), (2,13,2), (3,7,4), (3,8,2), (3,11,14), (4,3,6), (4,11,6), (4,13,8), (5,1,16), (5,4,4), (6,0,4), (6,11,4), (6,14,12), (7,10,20), (8,2,18), (8,6,2), (9,3,16), (9,13,4), (10,0,2), (10,4,16), (10,6,2), (11,7,20), (12,8,10), (12,10,10), (13,1,3), (13,2,3), (13,5,5), (13,12,9), (14,1,3), (14,4,3), (14,9,12), (14,12,3)]
private theorem wing_thin_15_39_receipt : allocReceiptNext 15 39 301 wing_thin_15_39_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_39_actual : GridSpan 15 39 55 (expected 15 39 55) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_39_receipt
#print axioms wing_thin_15_39_actual
private def wing_thin_15_41_arr : List (ℕ × ℕ × ℕ) := [(0,5,16), (0,8,5), (1,3,13), (1,4,2), (1,12,4), (1,13,2), (2,1,21), (3,9,3), (3,11,3), (3,13,15), (4,11,21), (5,1,12), (5,7,7), (5,10,2), (6,9,10), (6,12,11), (7,10,21), (8,2,13), (8,6,2), (8,10,3), (8,13,3), (9,2,11), (9,4,2), (9,5,4), (9,7,4), (10,8,21), (11,2,2), (11,3,2), (11,7,15), (11,9,2), (12,6,19), (12,11,2), (13,0,4), (13,4,11), (13,6,3), (13,12,3), (14,3,7), (14,5,3), (14,9,6), (14,12,3), (14,13,3)]
private theorem wing_thin_15_41_receipt : allocReceiptNext 15 41 316 wing_thin_15_41_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_41_actual : GridSpan 15 41 57 (expected 15 41 57) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_41_receipt
#print axioms wing_thin_15_41_actual
private def wing_thin_15_42_arr : List (ℕ × ℕ × ℕ) := [(0,4,19), (0,13,2), (1,6,22), (2,0,2), (2,7,12), (2,13,7), (3,0,5), (3,10,17), (4,2,22), (5,3,11), (5,13,10), (6,2,12), (6,5,10), (7,9,21), (8,0,5), (8,1,10), (8,12,7), (9,11,22), (10,12,21), (11,7,22), (12,4,2), (12,8,19), (13,0,6), (13,3,4), (13,5,12), (14,6,22)]
private theorem wing_thin_15_42_receipt : allocReceiptNext 15 42 324 wing_thin_15_42_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_42_actual : GridSpan 15 42 58 (expected 15 42 58) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_42_receipt
#print axioms wing_thin_15_42_actual
end RectangularH3.EarlyTransport46
