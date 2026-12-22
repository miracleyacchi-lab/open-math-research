import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_16_45_arr : List (ℕ × ℕ × ℕ) := [(0,2,3), (0,3,15), (0,8,5), (1,6,23), (2,1,2), (2,11,21), (3,5,2), (3,8,6), (3,10,2), (3,13,13), (4,0,8), (4,9,4), (4,10,9), (4,11,2), (5,12,23), (6,1,12), (6,14,11), (7,6,3), (7,9,2), (7,10,18), (8,2,17), (8,3,2), (8,7,4), (9,2,9), (9,3,12), (9,8,2), (10,9,23), (11,4,20), (11,6,3), (12,4,7), (12,7,16), (13,1,2), (13,4,2), (13,7,3), (13,8,16), (14,5,9), (14,11,3), (14,12,3), (14,13,8), (15,1,7), (15,5,5), (15,7,3), (15,14,9)]
private theorem wing_thin_16_45_receipt : allocReceiptNext 16 45 369 wing_thin_16_45_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_45_actual : GridSpan 16 45 62 (expected 16 45 62) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_45_receipt
#print axioms wing_thin_16_45_actual
private def wing_thin_16_46_arr : List (ℕ × ℕ × ℕ) := [(0,2,2), (0,5,4), (0,12,17), (1,0,6), (1,3,14), (1,6,4), (2,6,18), (2,12,3), (2,14,2), (3,6,8), (3,13,2), (3,14,12), (3,15,2), (4,1,23), (5,2,24), (6,0,13), (6,9,10), (7,5,3), (7,6,3), (7,10,3), (7,11,12), (7,13,3), (8,4,19), (8,11,2), (8,13,3), (9,6,2), (9,13,21), (10,3,2), (10,9,22), (11,0,17), (11,5,6), (12,0,2), (12,4,2), (12,7,14), (12,14,6), (13,2,10), (13,4,11), (13,8,2), (14,3,3), (14,4,3), (14,5,3), (14,7,4), (14,9,3), (14,11,5), (14,13,3), (15,2,2), (15,10,16), (15,11,2), (15,12,2), (15,14,2)]
private theorem wing_thin_16_46_receipt : allocReceiptNext 16 46 377 wing_thin_16_46_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_46_actual : GridSpan 16 46 63 (expected 16 46 63) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_46_receipt
#print axioms wing_thin_16_46_actual
end RectangularH3.EarlyTransport46
