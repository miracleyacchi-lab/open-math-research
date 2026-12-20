import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_16_32_arr : List (ℕ × ℕ × ℕ) := [(0,7,6), (0,13,10), (1,7,2), (1,14,2), (1,15,13), (2,0,13), (2,13,3), (3,5,5), (3,6,4), (3,10,6), (3,13,2), (4,2,14), (4,13,2), (5,0,11), (5,10,2), (5,11,4), (6,9,13), (6,11,3), (7,3,5), (7,6,8), (7,9,4), (8,12,17), (9,4,16), (10,1,6), (10,5,11), (11,9,3), (11,13,7), (11,14,6), (12,1,12), (12,6,5), (13,1,16), (14,2,10), (14,4,4), (14,5,3), (15,11,17)]
private theorem wing_thin_16_32_receipt : allocReceiptNext 16 32 265 wing_thin_16_32_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_32_actual : GridSpan 16 32 49 (expected 16 32 49) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_32_receipt
#print axioms wing_thin_16_32_actual
private def wing_thin_16_34_arr : List (ℕ × ℕ × ℕ) := [(0,6,9), (0,7,5), (0,10,3), (1,4,4), (1,8,14), (2,0,17), (3,6,2), (3,9,16), (4,13,17), (5,0,7), (5,11,8), (5,12,3), (6,8,7), (6,9,10), (7,4,10), (7,11,3), (7,14,5), (8,6,13), (8,7,5), (9,3,2), (9,4,3), (9,5,3), (9,12,9), (10,5,18), (11,1,5), (11,10,12), (12,3,15), (12,6,3), (13,0,2), (13,1,10), (13,6,5), (14,2,13), (14,11,5), (15,11,2), (15,13,16)]
private theorem wing_thin_16_34_receipt : allocReceiptNext 16 34 281 wing_thin_16_34_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_34_actual : GridSpan 16 34 51 (expected 16 34 51) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_34_receipt
#print axioms wing_thin_16_34_actual
private def wing_thin_16_35_arr : List (ℕ × ℕ × ℕ) := [(0,3,4), (0,12,3), (0,13,11), (1,10,18), (2,0,10), (2,4,6), (2,13,2), (3,1,6), (3,7,9), (3,8,3), (4,11,18), (5,7,5), (5,11,7), (5,14,6), (6,3,2), (6,4,13), (6,9,3), (7,6,18), (8,0,15), (8,14,3), (9,2,14), (9,6,2), (9,13,2), (10,8,18), (11,2,11), (11,9,3), (11,14,4), (12,1,16), (12,5,2), (13,3,14), (13,10,4), (14,9,7), (14,12,8), (14,13,3), (15,5,9), (15,7,7), (15,14,3)]
private theorem wing_thin_16_35_receipt : allocReceiptNext 16 35 289 wing_thin_16_35_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_16_35_actual : GridSpan 16 35 52 (expected 16 35 52) :=
  grid_of_allocReceipt_next (by decide) wing_thin_16_35_receipt
#print axioms wing_thin_16_35_actual
end RectangularH3.EarlyTransport46
