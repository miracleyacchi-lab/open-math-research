import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_52_arr : List (ℕ × ℕ × ℕ) := [(0,5,13), (0,11,13), (1,14,27), (2,4,18), (2,9,4), (2,14,4), (3,0,7), (3,2,2), (3,9,13), (3,15,5), (4,3,10), (4,8,14), (4,16,2), (5,0,6), (5,1,3), (5,3,5), (5,9,7), (5,14,6), (6,3,3), (6,8,18), (6,12,6), (7,10,4), (7,12,2), (7,13,20), (8,0,24), (8,15,3), (9,1,12), (9,7,14), (10,4,3), (10,6,3), (10,7,15), (10,9,3), (10,13,3), (11,2,14), (11,5,13), (12,2,5), (12,10,3), (12,15,18), (13,4,27), (14,3,5), (14,8,2), (14,12,19), (15,1,7), (15,9,3), (15,10,10), (15,12,7), (16,2,22), (16,12,2), (16,13,3)]
private theorem wing_thin_17_52_receipt : allocReceiptNext 17 52 452 wing_thin_17_52_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_52_actual : GridSpan 17 52 70 (expected 17 52 70) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_52_receipt
#print axioms wing_thin_17_52_actual
private def wing_thin_17_53_arr : List (ℕ × ℕ × ℕ) := [(0,6,27), (1,7,5), (1,14,22), (2,14,27), (3,2,11), (3,12,16), (4,3,8), (4,13,19), (5,1,27), (6,4,27), (7,0,5), (7,5,18), (7,9,4), (8,16,28), (9,11,27), (10,4,8), (10,12,19), (11,3,27), (12,2,24), (12,7,3), (13,7,27), (14,6,8), (14,10,3), (14,13,16), (15,1,4), (15,9,3), (15,10,16), (15,11,4), (16,8,10), (16,15,18)]
private theorem wing_thin_17_53_receipt : allocReceiptNext 17 53 461 wing_thin_17_53_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_53_actual : GridSpan 17 53 71 (expected 17 53 71) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_53_receipt
#print axioms wing_thin_17_53_actual
private def wing_thin_17_54_arr : List (ℕ × ℕ × ℕ) := [(0,5,27), (1,12,18), (1,14,10), (2,4,21), (2,11,2), (2,13,4), (3,0,2), (3,5,2), (3,8,10), (3,9,12), (3,14,2), (4,1,4), (4,3,14), (4,7,9), (5,1,3), (5,3,4), (5,7,3), (5,9,11), (5,13,7), (6,1,5), (6,3,2), (6,8,19), (6,11,2), (7,9,3), (7,13,24), (8,0,28), (9,7,22), (9,14,5), (10,4,3), (10,6,3), (10,9,3), (10,14,11), (10,15,5), (10,16,3), (11,0,15), (11,1,7), (11,2,6), (12,7,8), (12,9,2), (12,15,17), (13,0,2), (13,2,8), (13,4,18), (14,12,27), (15,1,4), (15,2,4), (15,3,3), (15,10,14), (15,14,3), (16,2,26), (16,15,2)]
private theorem wing_thin_17_54_receipt : allocReceiptNext 17 54 469 wing_thin_17_54_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_54_actual : GridSpan 17 54 72 (expected 17 54 72) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_54_receipt
#print axioms wing_thin_17_54_actual
end RectangularH3.EarlyTransport46
