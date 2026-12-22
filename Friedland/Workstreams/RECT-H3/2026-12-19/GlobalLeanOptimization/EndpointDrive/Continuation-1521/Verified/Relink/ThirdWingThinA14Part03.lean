import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_14_61_arr : List (ℕ × ℕ × ℕ) := [(0,5,31), (1,7,2), (1,9,29), (2,0,4), (2,7,15), (2,8,8), (2,10,4), (3,10,31), (4,0,2), (4,1,11), (4,6,10), (4,8,3), (4,10,5), (5,0,4), (5,10,3), (5,11,24), (6,3,22), (6,9,4), (6,12,3), (6,13,3), (7,12,28), (7,13,3), (8,4,29), (8,5,2), (9,1,31), (10,1,2), (10,8,29), (11,0,3), (11,4,5), (11,5,17), (11,8,6), (12,1,3), (12,2,3), (12,4,6), (12,9,19), (13,2,20), (13,3,4), (13,12,8)]
private theorem wing_thin_14_61_receipt : allocReceiptNext 14 61 436 wing_thin_14_61_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_61_actual : GridSpan 14 61 76 (expected 14 61 76) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_61_receipt
#print axioms wing_thin_14_61_actual
private def wing_thin_14_62_arr : List (ℕ × ℕ × ℕ) := [(0,6,28), (0,13,3), (1,7,27), (1,8,3), (1,11,2), (2,7,24), (2,8,5), (2,10,2), (3,0,4), (3,2,25), (3,12,3), (4,0,28), (4,11,4), (5,8,10), (5,11,14), (5,13,7), (6,0,9), (6,1,3), (6,3,12), (6,10,3), (6,12,5), (7,1,7), (7,12,25), (8,5,29), (8,10,2), (9,4,9), (9,6,3), (9,11,17), (9,13,3), (10,1,21), (10,8,11), (11,2,4), (11,5,25), (11,10,2), (12,3,8), (12,6,4), (12,9,20), (13,1,7), (13,8,25)]
private theorem wing_thin_14_62_receipt : allocReceiptNext 14 62 443 wing_thin_14_62_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_62_actual : GridSpan 14 62 77 (expected 14 62 77) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_62_receipt
#print axioms wing_thin_14_62_actual
private def wing_thin_14_63_arr : List (ℕ × ℕ × ℕ) := [(0,3,2), (0,5,27), (0,10,3), (1,3,16), (1,7,3), (1,13,13), (2,1,18), (2,4,2), (2,6,7), (2,7,5), (3,10,32), (4,0,18), (4,1,3), (4,10,11), (5,8,4), (5,11,18), (5,12,10), (6,3,17), (6,4,5), (6,8,4), (6,11,7), (7,1,3), (7,5,2), (7,12,27), (8,3,2), (8,4,28), (8,12,2), (9,1,32), (10,7,4), (10,8,28), (11,5,26), (11,6,2), (11,10,4), (12,5,5), (12,7,3), (12,9,24), (13,2,24), (13,4,4), (13,8,5)]
private theorem wing_thin_14_63_receipt : allocReceiptNext 14 63 450 wing_thin_14_63_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_63_actual : GridSpan 14 63 78 (expected 14 63 78) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_63_receipt
#print axioms wing_thin_14_63_actual
end RectangularH3.EarlyTransport46
