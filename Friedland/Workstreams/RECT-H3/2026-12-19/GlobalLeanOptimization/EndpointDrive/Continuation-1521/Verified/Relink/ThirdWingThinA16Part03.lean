import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_16_42_arr : List (ℕ × ℕ × ℕ) := [(0,2,5), (0,4,4), (0,7,10), (0,13,2), (1,0,2), (1,14,20), (2,0,18), (2,11,3), (3,7,8), (3,9,7), (3,11,7), (4,0,3), (4,13,18), (5,4,4), (5,11,18), (6,9,21), (7,0,3), (7,2,7), (7,4,6), (7,6,3), (7,9,3), (8,6,22), (9,4,3), (9,12,18), (10,1,3), (10,3,13), (10,5,6), (11,3,5), (11,10,16), (12,2,13), (12,6,9), (13,1,14), (13,5,7), (14,0,3), (14,4,3), (14,5,3), (14,10,4), (14,11,3), (14,13,6), (15,1,4), (15,2,2), (15,4,14), (15,13,2)]
private theorem wing_thin_16_42_receipt : allocReceiptNext 16 42 345 wing_thin_16_42_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_42_actual : GridSpan 16 42 59 (expected 16 42 59) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_42_receipt
#print axioms wing_thin_16_42_actual
private def wing_thin_16_43_arr : List (ℕ × ℕ × ℕ) := [(0,3,7), (0,6,10), (0,12,5), (1,10,22), (2,0,3), (2,8,12), (2,11,7), (3,5,15), (3,8,7), (4,2,2), (4,11,20), (5,1,7), (5,3,8), (5,4,2), (5,10,5), (6,0,4), (6,3,8), (6,4,7), (6,9,3), (7,12,9), (7,14,13), (8,4,12), (8,6,5), (8,10,5), (9,2,6), (9,4,4), (9,5,2), (9,8,8), (9,14,2), (10,9,19), (10,12,3), (11,7,22), (12,1,2), (12,2,13), (12,4,2), (12,7,5), (13,1,18), (13,3,4), (14,5,5), (14,9,3), (14,13,14), (15,2,3), (15,6,6), (15,11,3), (15,12,5), (15,14,6)]
private theorem wing_thin_16_43_receipt : allocReceiptNext 16 43 353 wing_thin_16_43_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_43_actual : GridSpan 16 43 60 (expected 16 43 60) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_43_receipt
#print axioms wing_thin_16_43_actual
private def wing_thin_16_44_arr : List (ℕ × ℕ × ℕ) := [(0,7,20), (0,11,2), (1,5,8), (1,15,15), (2,0,22), (3,9,5), (3,11,18), (4,13,22), (5,0,14), (5,9,9), (6,9,22), (7,4,13), (7,14,10), (8,6,16), (8,13,7), (9,5,2), (9,12,20), (10,3,17), (10,5,6), (11,5,2), (11,10,20), (12,3,3), (12,6,20), (13,1,20), (13,5,2), (14,2,18), (14,4,5), (15,11,16), (15,13,7)]
private theorem wing_thin_16_44_receipt : allocReceiptNext 16 44 361 wing_thin_16_44_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_44_actual : GridSpan 16 44 61 (expected 16 44 61) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_44_receipt
#print axioms wing_thin_16_44_actual
end RectangularH3.EarlyTransport46
