import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_15_49_arr : List (ℕ × ℕ × ℕ) := [(0,11,4), (0,12,21), (1,3,3), (1,8,22), (2,5,25), (3,2,5), (3,6,10), (3,12,10), (4,11,2), (4,13,23), (5,0,21), (5,4,4), (6,1,17), (6,10,3), (6,13,5), (7,3,10), (7,9,16), (8,4,22), (8,11,3), (9,0,6), (9,4,7), (9,14,12), (10,2,9), (10,9,16), (11,2,3), (11,5,20), (11,10,2), (12,7,2), (12,10,2), (12,11,21), (13,2,9), (13,10,13), (13,11,3), (14,3,5), (14,6,18), (14,12,3)]
private theorem wing_thin_15_49_receipt : allocReceiptNext 15 49 377 wing_thin_15_49_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_49_actual : GridSpan 15 49 65 (expected 15 49 65) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_49_receipt
#print axioms wing_thin_15_49_actual
private def wing_thin_15_50_arr : List (ℕ × ℕ × ℕ) := [(0,3,2), (0,7,15), (0,9,5), (0,11,3), (1,0,2), (1,6,4), (1,10,2), (1,12,18), (2,0,25), (3,2,3), (3,10,6), (3,13,14), (3,14,3), (4,1,9), (4,3,4), (4,7,4), (4,9,9), (5,2,25), (6,1,2), (6,11,24), (7,0,5), (7,1,20), (8,5,22), (8,7,4), (9,0,11), (9,7,15), (10,3,22), (10,8,3), (11,6,26), (12,8,25), (13,4,3), (13,10,12), (13,12,11), (14,1,8), (14,2,11), (14,10,5), (14,12,2)]
private theorem wing_thin_15_50_receipt : allocReceiptNext 15 50 384 wing_thin_15_50_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_50_actual : GridSpan 15 50 66 (expected 15 50 66) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_50_receipt
#print axioms wing_thin_15_50_actual
private def wing_thin_15_51_arr : List (ℕ × ℕ × ℕ) := [(0,8,2), (0,9,22), (0,12,2), (1,4,4), (1,6,20), (1,9,2), (2,5,20), (2,8,4), (2,12,2), (3,1,2), (3,6,4), (3,12,20), (4,13,26), (5,2,22), (5,4,2), (5,10,2), (6,1,17), (6,4,4), (6,9,5), (7,10,5), (7,11,12), (7,12,3), (7,14,7), (8,4,21), (8,6,5), (9,2,12), (9,13,14), (10,2,26), (11,5,2), (11,8,6), (11,9,9), (11,10,7), (11,13,2), (12,9,26), (13,0,6), (13,5,8), (13,6,3), (13,11,6), (13,12,3), (14,3,19), (14,10,8)]
private theorem wing_thin_15_51_receipt : allocReceiptNext 15 51 392 wing_thin_15_51_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_51_actual : GridSpan 15 51 67 (expected 15 51 67) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_51_receipt
#print axioms wing_thin_15_51_actual
end RectangularH3.EarlyTransport46
