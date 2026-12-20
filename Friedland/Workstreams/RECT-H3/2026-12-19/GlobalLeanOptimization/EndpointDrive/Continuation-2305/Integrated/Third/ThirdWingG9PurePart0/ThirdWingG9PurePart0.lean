import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_g9_14_51_arr : List (ℕ × ℕ × ℕ) := [(0,8,2), (0,9,24), (1,9,26), (2,0,3), (2,1,2), (2,8,16), (2,10,5), (3,2,23), (3,12,3), (4,10,3), (4,12,23), (5,1,10), (5,3,13), (5,4,3), (6,0,5), (6,10,4), (6,11,18), (7,3,11), (7,5,15), (8,5,19), (8,7,7), (9,4,20), (9,5,2), (9,8,4), (10,4,20), (10,12,6), (11,2,26), (12,0,8), (12,1,3), (12,4,5), (12,7,3), (12,8,7), (13,1,4), (13,7,10), (13,10,10), (13,12,3)]
private theorem wing_g9_14_51_receipt : allocReceiptNext 14 51 366 wing_g9_14_51_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_14_51_actual : GridSpan 14 51 66 (expected 14 51 66) :=
  grid_of_allocReceipt_next (by decide) wing_g9_14_51_receipt
#print axioms wing_g9_14_51_actual
private def wing_g9_15_38_arr : List (ℕ × ℕ × ℕ) := [(0,4,19), (1,0,20), (2,7,19), (3,8,4), (3,10,10), (3,12,6), (4,2,20), (5,2,10), (5,4,4), (5,7,5), (6,5,15), (6,8,5), (7,0,2), (7,9,7), (7,10,10), (8,5,8), (8,13,12), (9,0,3), (9,4,4), (9,11,13), (10,0,6), (10,6,2), (10,12,11), (11,7,2), (11,9,18), (12,1,2), (12,3,12), (12,8,2), (12,11,3), (13,1,13), (13,3,3), (13,12,4), (14,6,16), (14,7,4)]
private theorem wing_g9_15_38_receipt : allocReceiptNext 15 38 294 wing_g9_15_38_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_15_38_actual : GridSpan 15 38 54 (expected 15 38 54) :=
  grid_of_allocReceipt_next (by decide) wing_g9_15_38_receipt
#print axioms wing_g9_15_38_actual
private def wing_g9_17_49_arr : List (ℕ × ℕ × ℕ) := [(0,6,25), (1,4,3), (1,14,22), (2,1,2), (2,7,4), (2,14,19), (3,11,2), (3,12,23), (4,2,2), (4,6,6), (4,13,17), (5,1,15), (5,4,2), (5,7,3), (5,11,5), (6,2,2), (6,4,23), (7,3,3), (7,5,14), (7,13,8), (8,16,26), (9,11,25), (10,0,11), (10,2,3), (10,4,6), (10,9,5), (11,3,6), (11,9,5), (11,14,9), (11,15,5), (12,2,25), (13,7,25), (14,0,5), (14,2,2), (14,3,13), (14,5,3), (14,10,2), (15,0,6), (15,10,15), (15,12,4), (16,1,7), (16,3,3), (16,8,3), (16,15,13)]
private theorem wing_g9_17_49_receipt : allocReceiptNext 17 49 427 wing_g9_17_49_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_17_49_actual : GridSpan 17 49 67 (expected 17 49 67) :=
  grid_of_allocReceipt_next (by decide) wing_g9_17_49_receipt
#print axioms wing_g9_17_49_actual
end RectangularH3.EarlyTransport46
