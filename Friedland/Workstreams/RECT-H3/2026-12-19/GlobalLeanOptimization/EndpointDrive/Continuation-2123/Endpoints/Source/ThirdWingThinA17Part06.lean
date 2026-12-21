import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_61_arr : List (ℕ × ℕ × ℕ) := [(0,6,21), (0,11,10), (1,7,31), (2,6,31), (3,12,31), (4,3,7), (4,9,4), (4,15,20), (5,1,31), (6,4,22), (6,5,5), (6,8,4), (7,0,7), (7,5,9), (7,9,7), (7,13,8), (8,2,8), (8,14,21), (8,15,3), (9,11,26), (9,13,5), (10,1,2), (10,4,27), (10,12,2), (11,3,29), (11,15,2), (12,0,7), (12,2,24), (13,2,3), (13,7,12), (13,11,13), (13,15,3), (14,3,15), (14,13,16), (15,9,5), (15,10,23), (15,14,3), (16,1,5), (16,5,10), (16,11,3), (16,12,5), (16,13,3), (16,15,6)]
private theorem wing_thin_17_61_receipt : allocReceiptNext 17 61 529 wing_thin_17_61_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_61_actual : GridSpan 17 61 79 (expected 17 61 79) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_61_receipt
#print axioms wing_thin_17_61_actual
private def wing_thin_17_62_arr : List (ℕ × ℕ × ℕ) := [(0,5,28), (0,9,3), (1,4,24), (1,6,2), (1,8,6), (2,0,4), (2,11,10), (2,12,17), (3,2,4), (3,5,7), (3,11,21), (4,7,26), (4,16,6), (5,3,5), (5,9,26), (6,5,9), (6,8,4), (6,12,3), (6,13,3), (6,14,10), (6,16,3), (7,5,27), (7,11,2), (7,15,3), (8,0,31), (9,2,13), (9,6,4), (9,8,10), (9,15,5), (10,14,32), (11,0,17), (11,2,14), (12,6,11), (12,8,4), (12,9,3), (12,10,3), (12,15,11), (13,1,27), (13,2,5), (14,3,24), (14,5,2), (14,7,5), (15,1,7), (15,4,14), (15,6,3), (15,12,8), (16,3,7), (16,8,11), (16,10,14)]
private theorem wing_thin_17_62_receipt : allocReceiptNext 17 62 538 wing_thin_17_62_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_62_actual : GridSpan 17 62 80 (expected 17 62 80) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_62_receipt
#print axioms wing_thin_17_62_actual
private def wing_thin_17_63_arr : List (ℕ × ℕ × ℕ) := [(0,6,28), (0,10,4), (1,7,32), (2,5,7), (2,6,8), (2,14,17), (3,2,28), (3,10,4), (4,1,5), (4,3,16), (4,6,9), (4,9,2), (5,1,26), (5,14,6), (6,4,11), (6,8,21), (7,0,4), (7,2,8), (7,9,6), (7,12,7), (7,14,7), (8,0,3), (8,10,4), (8,12,3), (8,15,23), (9,1,2), (9,5,4), (9,11,11), (9,12,15), (10,2,6), (10,5,23), (10,8,3), (11,3,29), (11,10,3), (12,9,2), (12,10,30), (13,0,11), (13,4,6), (13,7,11), (13,11,4), (14,1,6), (14,5,2), (14,7,2), (14,11,2), (14,13,20), (15,4,4), (15,11,9), (15,12,12), (15,13,3), (15,14,4), (16,1,3), (16,4,10), (16,5,5), (16,11,5), (16,13,10)]
private theorem wing_thin_17_63_receipt : allocReceiptNext 17 63 546 wing_thin_17_63_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_63_actual : GridSpan 17 63 81 (expected 17 63 81) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_63_receipt
#print axioms wing_thin_17_63_actual
end RectangularH3.EarlyTransport46
