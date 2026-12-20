import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_15_52_arr : List (ℕ × ℕ × ℕ) := [(0,7,24), (0,11,2), (1,0,11), (1,3,4), (1,4,2), (1,8,3), (1,11,4), (1,12,3), (2,4,4), (2,13,22), (3,0,10), (3,1,3), (3,5,4), (3,11,4), (3,13,3), (3,14,3), (4,3,2), (4,7,19), (4,9,6), (5,1,2), (5,2,22), (5,12,2), (6,4,7), (6,10,4), (6,11,8), (6,12,6), (6,13,2), (7,1,26), (8,0,3), (8,5,17), (8,10,7), (9,0,12), (9,1,2), (9,2,2), (9,8,11), (10,3,24), (10,5,2), (11,6,27), (12,7,2), (12,8,17), (12,11,7), (13,10,12), (13,12,15), (14,2,20), (14,6,2), (14,10,2), (14,12,3)]
private theorem wing_thin_15_52_receipt : allocReceiptNext 15 52 399 wing_thin_15_52_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_52_actual : GridSpan 15 52 68 (expected 15 52 68) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_52_receipt
#print axioms wing_thin_15_52_actual
private def wing_thin_15_53_arr : List (ℕ × ℕ × ℕ) := [(0,4,8), (0,9,15), (0,13,4), (1,5,3), (1,11,24), (2,1,2), (2,12,19), (2,14,6), (3,1,4), (3,8,5), (3,12,18), (4,1,22), (4,3,5), (5,2,15), (5,3,10), (5,4,2), (6,9,3), (6,10,17), (6,11,7), (7,1,5), (7,5,3), (7,6,20), (8,4,27), (9,5,2), (9,13,22), (9,14,3), (10,5,27), (11,7,12), (11,8,9), (11,10,2), (11,13,4), (12,7,27), (13,0,6), (13,2,11), (13,9,10), (14,3,14), (14,10,3), (14,11,6), (14,13,5)]
private theorem wing_thin_15_53_receipt : allocReceiptNext 15 53 407 wing_thin_15_53_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_53_actual : GridSpan 15 53 69 (expected 15 53 69) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_53_receipt
#print axioms wing_thin_15_53_actual
private def wing_thin_15_54_arr : List (ℕ × ℕ × ℕ) := [(0,7,27), (1,12,18), (1,14,10), (2,0,17), (2,1,7), (2,11,3), (3,2,3), (3,6,3), (3,8,3), (3,11,3), (3,13,16), (4,2,3), (4,6,25), (5,2,27), (6,4,4), (6,10,4), (6,11,20), (7,1,25), (7,3,2), (8,2,5), (8,5,23), (9,0,26), (9,3,2), (10,3,27), (11,0,3), (11,7,11), (11,9,6), (11,14,8), (12,8,25), (12,11,2), (13,4,3), (13,7,4), (13,10,21), (14,12,28)]
private theorem wing_thin_15_54_receipt : allocReceiptNext 15 54 414 wing_thin_15_54_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_54_actual : GridSpan 15 54 70 (expected 15 54 70) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_54_receipt
#print axioms wing_thin_15_54_actual
end RectangularH3.EarlyTransport46
