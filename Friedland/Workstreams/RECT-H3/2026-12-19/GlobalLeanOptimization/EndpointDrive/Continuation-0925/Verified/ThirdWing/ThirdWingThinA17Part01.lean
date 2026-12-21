import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_36_arr : List (ℕ × ℕ × ℕ) := [(0,6,5), (0,10,13), (1,7,11), (1,15,8), (2,4,12), (2,9,2), (2,13,4), (3,14,19), (4,0,9), (4,2,2), (4,10,3), (4,15,4), (5,3,11), (5,9,2), (5,14,6), (6,8,18), (7,2,17), (7,13,2), (8,12,18), (9,6,6), (9,12,5), (9,13,5), (9,14,3), (10,5,8), (10,8,10), (11,0,4), (11,1,4), (11,2,9), (11,16,2), (12,4,16), (12,5,2), (13,0,3), (13,6,9), (13,9,7), (14,0,12), (14,11,6), (15,5,3), (15,6,4), (15,10,3), (15,11,4), (15,12,5), (16,1,7), (16,10,12)]
private theorem wing_thin_17_36_receipt : allocReceiptNext 17 36 315 wing_thin_17_36_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_36_actual : GridSpan 17 36 54 (expected 17 36 54) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_36_receipt
#print axioms wing_thin_17_36_actual
private def wing_thin_17_37_arr : List (ℕ × ℕ × ℕ) := [(0,2,15), (0,8,2), (0,12,2), (1,12,19), (2,4,2), (2,11,17), (3,7,2), (3,13,17), (4,7,2), (4,9,15), (4,11,2), (5,1,12), (5,10,2), (5,14,3), (5,15,2), (6,3,11), (6,5,8), (7,4,19), (8,10,2), (8,14,2), (8,15,15), (9,8,3), (9,14,16), (10,1,4), (10,2,3), (10,8,12), (11,9,17), (11,10,2), (12,3,15), (12,8,4), (13,2,2), (13,7,17), (14,11,2), (14,13,17), (15,0,3), (15,1,3), (15,5,3), (15,6,10), (16,3,4), (16,5,3), (16,9,3), (16,10,7), (16,15,3)]
private theorem wing_thin_17_37_receipt : allocReceiptNext 17 37 324 wing_thin_17_37_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_37_actual : GridSpan 17 37 55 (expected 17 37 55) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_37_receipt
#print axioms wing_thin_17_37_actual
private def wing_thin_17_38_arr : List (ℕ × ℕ × ℕ) := [(0,2,11), (0,4,3), (0,10,5), (1,12,10), (1,14,10), (2,1,11), (2,6,2), (2,7,6), (3,14,20), (4,1,2), (4,3,7), (4,6,7), (4,9,3), (5,7,7), (5,8,10), (5,9,3), (6,4,7), (6,8,9), (6,12,3), (7,2,17), (7,15,3), (8,0,3), (8,10,5), (8,12,11), (9,13,11), (9,15,9), (10,5,16), (10,15,3), (11,0,4), (11,4,8), (11,6,3), (11,9,5), (12,4,6), (12,6,11), (12,11,2), (13,2,2), (13,10,18), (14,0,13), (14,3,4), (14,9,2), (15,0,5), (15,4,3), (15,6,4), (15,8,5), (15,12,3), (16,3,2), (16,8,3), (16,10,2), (16,11,11), (16,13,2)]
private theorem wing_thin_17_38_receipt : allocReceiptNext 17 38 332 wing_thin_17_38_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_38_actual : GridSpan 17 38 56 (expected 17 38 56) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_38_receipt
#print axioms wing_thin_17_38_actual
end RectangularH3.EarlyTransport46
