import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_15_46_arr : List (ℕ × ℕ × ℕ) := [(0,7,23), (1,0,3), (1,3,9), (1,12,12), (2,0,21), (2,6,2), (3,8,3), (3,11,10), (3,12,11), (4,6,3), (4,9,19), (4,13,2), (5,3,17), (5,13,6), (6,0,6), (6,11,3), (6,13,15), (7,2,3), (7,6,3), (7,10,15), (7,14,2), (8,5,16), (8,10,8), (9,8,24), (10,0,2), (10,2,21), (11,4,9), (11,6,15), (12,0,6), (12,4,2), (12,7,15), (13,1,12), (13,2,5), (13,5,3), (13,10,4), (14,2,16), (14,12,8)]
private theorem wing_thin_15_46_receipt : allocReceiptNext 15 46 354 wing_thin_15_46_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_46_actual : GridSpan 15 46 62 (expected 15 46 62) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_46_receipt
#print axioms wing_thin_15_46_actual
private def wing_thin_15_47_arr : List (ℕ × ℕ × ℕ) := [(0,9,24), (1,6,3), (1,9,21), (2,5,24), (3,2,9), (3,12,15), (4,2,21), (4,13,3), (5,0,20), (5,7,4), (6,1,16), (6,12,8), (7,3,5), (7,4,7), (7,6,9), (7,13,4), (8,0,4), (8,4,20), (9,7,4), (9,13,20), (10,2,2), (10,4,2), (10,5,20), (11,2,10), (11,4,5), (11,8,9), (12,4,4), (12,7,20), (13,6,5), (13,10,3), (13,11,16), (14,3,11), (14,10,14)]
private theorem wing_thin_15_47_receipt : allocReceiptNext 15 47 362 wing_thin_15_47_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_47_actual : GridSpan 15 47 63 (expected 15 47 63) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_47_receipt
#print axioms wing_thin_15_47_actual
private def wing_thin_15_48_arr : List (ℕ × ℕ × ℕ) := [(0,3,3), (0,4,8), (0,7,13), (1,12,25), (2,0,24), (3,2,3), (3,6,5), (3,7,5), (3,13,12), (4,1,2), (4,6,2), (4,9,7), (4,14,14), (5,3,22), (5,11,2), (6,11,23), (6,13,2), (7,1,24), (8,2,4), (8,5,13), (8,12,8), (9,4,6), (9,6,4), (9,8,15), (10,0,21), (10,9,3), (11,5,14), (11,6,9), (11,9,2), (12,2,7), (12,7,17), (13,8,5), (13,10,20), (14,2,21), (14,9,4)]
private theorem wing_thin_15_48_receipt : allocReceiptNext 15 48 369 wing_thin_15_48_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_48_actual : GridSpan 15 48 64 (expected 15 48 64) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_48_receipt
#print axioms wing_thin_15_48_actual
end RectangularH3.EarlyTransport46
