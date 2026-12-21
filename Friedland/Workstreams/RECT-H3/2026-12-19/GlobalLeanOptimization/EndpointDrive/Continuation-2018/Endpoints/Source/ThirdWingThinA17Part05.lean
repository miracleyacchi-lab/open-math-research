import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_58_arr : List (ℕ × ℕ × ℕ) := [(0,4,3), (0,5,26), (1,3,2), (1,4,2), (1,14,26), (2,4,2), (2,5,2), (2,8,2), (2,12,20), (2,14,3), (3,0,24), (3,15,6), (4,1,5), (4,3,20), (4,11,2), (4,12,2), (5,2,13), (5,3,5), (5,9,5), (5,14,4), (5,15,3), (6,8,28), (6,15,2), (7,5,3), (7,13,26), (8,0,9), (8,4,7), (8,10,2), (8,14,7), (8,16,5), (9,1,27), (9,4,2), (10,7,27), (10,9,3), (11,9,30), (12,4,3), (12,8,2), (12,9,3), (12,11,3), (12,15,18), (13,4,30), (14,5,2), (14,12,27), (15,0,8), (15,2,12), (15,6,3), (15,13,3), (15,14,4), (16,10,30)]
private theorem wing_thin_17_58_receipt : allocReceiptNext 17 58 503 wing_thin_17_58_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_58_actual : GridSpan 17 58 76 (expected 17 58 76) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_58_receipt
#print axioms wing_thin_17_58_actual
private def wing_thin_17_59_arr : List (ℕ × ℕ × ℕ) := [(0,2,2), (0,6,26), (0,15,2), (1,4,3), (1,7,10), (1,11,3), (1,14,14), (2,6,3), (2,8,4), (2,14,23), (3,2,10), (3,7,4), (3,12,16), (4,3,14), (4,13,16), (5,1,26), (5,14,4), (6,4,26), (6,16,4), (7,0,6), (7,5,18), (7,9,3), (7,12,3), (8,4,3), (8,6,3), (8,10,3), (8,16,22), (9,2,4), (9,11,26), (10,4,7), (10,12,19), (10,15,4), (11,0,2), (11,3,26), (11,8,2), (12,2,26), (12,9,2), (12,11,2), (13,5,3), (13,7,27), (14,3,2), (14,5,2), (14,6,7), (14,13,19), (15,1,9), (15,9,3), (15,10,13), (15,11,5), (16,8,5), (16,10,5), (16,13,3), (16,15,18)]
private theorem wing_thin_17_59_receipt : allocReceiptNext 17 59 512 wing_thin_17_59_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_59_actual : GridSpan 17 59 77 (expected 17 59 77) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_59_receipt
#print axioms wing_thin_17_59_actual
private def wing_thin_17_60_arr : List (ℕ × ℕ × ℕ) := [(0,2,14), (0,7,12), (0,13,2), (0,14,2), (1,10,2), (1,14,23), (1,16,6), (2,4,4), (2,11,2), (2,12,24), (3,0,31), (4,3,22), (4,14,8), (5,1,4), (5,2,3), (5,10,15), (5,14,9), (6,8,31), (7,13,30), (8,0,2), (8,7,27), (8,11,2), (9,1,16), (9,7,12), (9,11,2), (10,5,14), (10,9,17), (11,0,12), (11,9,17), (11,13,2), (12,15,30), (13,4,31), (14,8,3), (14,12,27), (15,0,3), (15,1,5), (15,2,14), (15,3,3), (15,5,3), (15,6,3), (16,2,3), (16,3,6), (16,4,16), (16,10,2), (16,15,4)]
private theorem wing_thin_17_60_receipt : allocReceiptNext 17 60 520 wing_thin_17_60_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_60_actual : GridSpan 17 60 78 (expected 17 60 78) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_60_receipt
#print axioms wing_thin_17_60_actual
end RectangularH3.EarlyTransport46
