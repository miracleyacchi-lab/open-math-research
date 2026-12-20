import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_14_52_arr : List (ℕ × ℕ × ℕ) := [(0,3,2), (0,6,15), (0,7,9), (1,3,24), (1,10,3), (2,7,24), (2,11,2), (3,1,3), (3,2,18), (3,5,6), (4,0,17), (4,6,10), (5,11,23), (5,12,3), (6,3,13), (6,8,4), (6,9,10), (7,12,27), (8,0,13), (8,13,13), (9,2,4), (9,5,16), (9,8,7), (10,1,2), (10,6,3), (10,8,22), (11,0,20), (11,4,6), (12,0,3), (12,6,3), (12,9,5), (12,10,6), (12,11,10), (13,1,24), (13,10,3)]
private theorem wing_thin_14_52_receipt : allocReceiptNext 14 52 373 wing_thin_14_52_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_52_actual : GridSpan 14 52 67 (expected 14 52 67) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_52_receipt
#print axioms wing_thin_14_52_actual
private def wing_thin_14_53_arr : List (ℕ × ℕ × ℕ) := [(0,9,23), (0,11,4), (1,11,27), (2,9,4), (2,12,23), (3,1,22), (3,5,3), (3,11,2), (4,2,25), (4,12,2), (5,0,4), (5,1,3), (5,2,3), (5,3,17), (6,0,3), (6,3,3), (6,10,19), (6,12,3), (7,2,2), (7,5,17), (7,9,2), (7,11,6), (8,5,27), (9,1,12), (9,5,7), (9,12,8), (10,13,27), (11,6,27), (12,2,3), (12,8,19), (12,9,5), (13,4,19), (13,7,9)]
private theorem wing_thin_14_53_receipt : allocReceiptNext 14 53 380 wing_thin_14_53_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_53_actual : GridSpan 14 53 68 (expected 14 53 68) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_53_receipt
#print axioms wing_thin_14_53_actual
private def wing_thin_14_54_arr : List (ℕ × ℕ × ℕ) := [(0,6,3), (0,9,24), (1,3,26), (1,8,2), (2,7,24), (2,12,3), (3,1,3), (3,2,19), (3,10,3), (3,12,3), (4,0,24), (4,2,2), (4,8,2), (5,11,27), (6,3,5), (6,5,9), (6,8,7), (6,11,3), (6,12,4), (7,0,15), (7,4,5), (7,9,2), (7,12,4), (7,13,2), (8,4,2), (8,6,3), (8,13,22), (9,0,3), (9,1,12), (9,5,4), (9,6,3), (9,12,6), (10,8,28), (11,0,2), (11,5,25), (12,2,3), (12,3,11), (12,6,11), (12,9,3), (13,1,6), (13,10,2), (13,11,20)]
private theorem wing_thin_14_54_receipt : allocReceiptNext 14 54 387 wing_thin_14_54_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_54_actual : GridSpan 14 54 69 (expected 14 54 69) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_54_receipt
#print axioms wing_thin_14_54_actual
end RectangularH3.EarlyTransport46
