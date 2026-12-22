import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_16_39_arr : List (ℕ × ℕ × ℕ) := [(0,3,14), (0,10,6), (1,3,18), (1,15,2), (2,6,5), (2,13,15), (3,10,5), (3,12,6), (3,14,9), (4,6,2), (4,7,15), (4,15,3), (5,0,14), (5,10,6), (6,11,20), (7,1,2), (7,10,4), (7,14,14), (8,1,2), (8,4,18), (9,8,7), (9,12,13), (10,9,16), (10,12,4), (11,6,16), (11,10,2), (11,13,2), (12,2,17), (12,11,3), (13,1,20), (14,4,3), (14,5,12), (14,8,5), (15,2,3), (15,7,4), (15,8,3), (15,9,4), (15,13,3), (15,14,4)]
private theorem wing_thin_16_39_receipt : allocReceiptNext 16 39 321 wing_thin_16_39_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_39_actual : GridSpan 16 39 56 (expected 16 39 56) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_39_receipt
#print axioms wing_thin_16_39_actual
private def wing_thin_16_40_arr : List (ℕ × ℕ × ℕ) := [(0,7,17), (0,11,3), (1,5,12), (1,7,4), (1,10,5), (2,0,18), (2,13,2), (3,9,10), (3,11,11), (4,0,4), (4,13,16), (5,0,10), (5,11,11), (6,9,20), (7,3,3), (7,4,13), (7,14,5), (8,6,21), (9,5,2), (9,7,3), (9,12,15), (10,5,2), (10,8,11), (10,12,2), (10,14,6), (11,1,5), (11,2,6), (11,6,2), (11,10,7), (12,3,10), (12,6,9), (12,10,2), (13,1,11), (13,2,4), (13,9,2), (13,10,3), (14,2,16), (14,4,5), (15,11,7), (15,13,14)]
private theorem wing_thin_16_40_receipt : allocReceiptNext 16 40 329 wing_thin_16_40_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_40_actual : GridSpan 16 40 57 (expected 16 40 57) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_40_receipt
#print axioms wing_thin_16_40_actual
private def wing_thin_16_41_arr : List (ℕ × ℕ × ℕ) := [(0,6,8), (0,8,10), (0,11,3), (1,9,9), (1,10,12), (2,0,3), (2,6,2), (2,11,13), (2,14,3), (3,7,3), (3,12,2), (3,14,16), (4,3,18), (4,11,3), (5,2,4), (5,3,5), (5,4,12), (6,1,4), (6,4,17), (7,6,6), (7,9,2), (7,10,13), (8,6,3), (8,12,18), (9,2,19), (9,8,2), (10,9,21), (11,6,9), (11,7,12), (12,1,15), (12,14,6), (13,0,3), (13,2,2), (13,7,10), (13,8,3), (13,12,3), (14,8,5), (14,11,3), (14,13,13), (15,1,3), (15,3,3), (15,5,13), (15,12,3)]
private theorem wing_thin_16_41_receipt : allocReceiptNext 16 41 337 wing_thin_16_41_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_41_actual : GridSpan 16 41 58 (expected 16 41 58) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_41_receipt
#print axioms wing_thin_16_41_actual
end RectangularH3.EarlyTransport46
