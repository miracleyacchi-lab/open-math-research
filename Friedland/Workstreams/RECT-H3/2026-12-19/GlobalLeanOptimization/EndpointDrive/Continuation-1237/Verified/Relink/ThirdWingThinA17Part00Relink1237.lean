-- Coherent relink consumer 2026-12-22; staged against independently accepted fe118… Bridge, not the historical object.
import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_28_arr : List (ℕ × ℕ × ℕ) := [(0,2,14), (1,7,3), (1,8,6), (1,9,3), (1,15,3), (2,16,14), (3,6,5), (3,13,8), (3,14,2), (4,16,14), (5,0,6), (5,3,9), (6,8,14), (7,2,6), (7,16,9), (8,12,14), (9,13,15), (10,5,14), (11,6,15), (12,4,14), (13,1,7), (13,10,8), (14,0,14), (15,4,3), (15,12,3), (15,14,9), (16,10,12), (16,11,3)]
private theorem wing_thin_17_28_receipt : allocReceiptNext 17 28 247 wing_thin_17_28_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_28_actual : GridSpan 17 28 46 (expected 17 28 46) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_28_receipt
#print axioms wing_thin_17_28_actual
private def wing_thin_17_32_arr : List (ℕ × ℕ × ℕ) := [(0,2,12), (0,10,4), (1,7,7), (1,8,3), (1,9,7), (2,16,16), (3,6,7), (3,13,6), (3,14,4), (4,16,16), (5,0,8), (5,3,7), (5,4,2), (6,8,16), (7,2,12), (7,16,5), (8,12,16), (9,13,10), (9,15,7), (10,5,11), (10,8,5), (11,6,17), (12,4,16), (13,1,7), (13,10,10), (14,0,16), (15,4,3), (15,12,4), (15,14,10), (16,10,10), (16,11,7)]
private theorem wing_thin_17_32_receipt : allocReceiptNext 17 32 281 wing_thin_17_32_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_32_actual : GridSpan 17 32 50 (expected 17 32 50) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_32_receipt
#print axioms wing_thin_17_32_actual
private def wing_thin_17_34_arr : List (ℕ × ℕ × ℕ) := [(0,10,17), (1,0,2), (1,6,2), (1,12,7), (1,13,7), (2,4,8), (2,5,9), (3,7,3), (3,12,2), (3,14,13), (4,2,8), (4,7,3), (4,9,2), (4,16,4), (5,0,13), (5,1,2), (5,3,3), (6,8,17), (7,2,18), (8,12,17), (9,8,7), (9,14,2), (9,15,9), (10,4,6), (10,6,9), (10,8,2), (11,0,6), (11,14,12), (12,4,2), (12,6,3), (12,7,3), (12,9,9), (13,4,4), (13,10,14), (14,1,8), (14,3,6), (14,9,3), (15,0,3), (15,4,3), (15,6,3), (15,9,6), (15,13,3), (16,6,6), (16,10,3), (16,11,9)]
private theorem wing_thin_17_34_receipt : allocReceiptNext 17 34 298 wing_thin_17_34_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_34_actual : GridSpan 17 34 52 (expected 17 34 52) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_34_receipt
#print axioms wing_thin_17_34_actual
end RectangularH3.EarlyTransport46

