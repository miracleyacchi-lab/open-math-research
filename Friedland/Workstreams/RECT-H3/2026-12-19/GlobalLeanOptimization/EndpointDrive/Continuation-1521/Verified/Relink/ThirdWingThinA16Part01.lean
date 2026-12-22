import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_16_36_arr : List (ℕ × ℕ × ℕ) := [(0,6,5), (0,7,8), (0,10,2), (0,11,3), (1,12,2), (1,13,2), (1,15,15), (2,0,16), (2,6,2), (3,9,9), (3,11,10), (4,13,18), (5,0,14), (5,11,5), (6,9,18), (7,1,4), (7,4,9), (7,14,6), (8,6,19), (9,0,2), (9,12,16), (10,5,7), (10,12,10), (10,13,2), (11,5,5), (11,7,2), (11,10,11), (12,3,12), (12,6,5), (12,11,2), (13,1,16), (13,7,2), (14,2,14), (14,4,5), (15,9,2), (15,11,8), (15,13,9)]
private theorem wing_thin_16_36_receipt : allocReceiptNext 16 36 297 wing_thin_16_36_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_36_actual : GridSpan 16 36 53 (expected 16 36 53) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_36_receipt
#print axioms wing_thin_16_36_actual
private def wing_thin_16_37_arr : List (ℕ × ℕ × ℕ) := [(0,6,2), (0,8,6), (0,15,11), (1,10,19), (2,4,17), (2,11,2), (3,12,17), (3,14,2), (4,11,19), (5,3,16), (5,12,3), (6,5,2), (6,15,17), (7,6,17), (7,10,2), (8,0,17), (8,12,2), (9,4,4), (9,8,15), (10,7,4), (10,9,15), (11,6,2), (11,7,17), (12,1,13), (12,2,6), (13,1,8), (13,3,5), (13,9,6), (14,2,8), (14,13,11), (15,5,10), (15,14,10)]
private theorem wing_thin_16_37_receipt : allocReceiptNext 16 37 305 wing_thin_16_37_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_37_actual : GridSpan 16 37 54 (expected 16 37 54) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_37_receipt
#print axioms wing_thin_16_37_actual
private def wing_thin_16_38_arr : List (ℕ × ℕ × ℕ) := [(0,7,16), (0,14,3), (1,11,11), (1,12,6), (1,14,3), (2,0,12), (2,4,5), (2,6,2), (3,9,20), (4,0,2), (4,13,15), (4,14,2), (5,11,20), (6,0,11), (6,9,8), (7,3,3), (7,4,11), (7,13,3), (7,14,3), (8,6,20), (9,1,6), (9,12,13), (10,5,18), (10,9,2), (11,0,2), (11,4,2), (11,5,15), (12,3,4), (12,10,16), (13,0,3), (13,1,7), (13,6,9), (14,2,15), (14,3,5), (15,1,2), (15,4,2), (15,12,7), (15,13,9)]
private theorem wing_thin_16_38_receipt : allocReceiptNext 16 38 313 wing_thin_16_38_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_38_actual : GridSpan 16 38 55 (expected 16 38 55) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_38_receipt
#print axioms wing_thin_16_38_actual
end RectangularH3.EarlyTransport46
