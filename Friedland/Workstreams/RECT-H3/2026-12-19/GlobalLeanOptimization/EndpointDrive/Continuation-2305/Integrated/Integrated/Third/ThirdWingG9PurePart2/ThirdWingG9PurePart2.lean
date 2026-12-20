import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_g9_22_27_arr : List (ℕ × ℕ × ℕ) := [(0,15,13), (1,16,14), (2,1,14), (3,5,7), (3,11,7), (4,8,7), (4,20,7), (5,4,14), (6,19,14), (7,0,7), (7,12,7), (8,0,7), (8,13,7), (9,6,14), (10,2,7), (10,18,7), (11,8,14), (12,7,7), (12,9,7), (13,0,14), (14,0,7), (14,17,7), (15,1,5), (15,4,9), (16,15,14), (17,3,7), (17,21,7), (18,14,14), (19,0,7), (19,10,7), (20,15,14), (21,5,14)]
private theorem wing_g9_22_27_receipt : allocReceiptNext 22 27 307 wing_g9_22_27_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_22_27_actual : GridSpan 22 27 50 (expected 22 27 50) :=
  grid_of_allocReceipt_next (by decide) wing_g9_22_27_receipt
#print axioms wing_g9_22_27_actual
private def wing_g9_23_52_arr : List (ℕ × ℕ × ℕ) := [(0,8,22), (0,13,4), (1,10,3), (1,11,7), (1,12,17), (2,7,26), (3,13,10), (3,21,17), (4,10,26), (5,9,10), (5,19,17), (6,9,3), (6,11,6), (6,14,17), (7,4,20), (7,20,7), (8,2,27), (9,13,26), (10,18,27), (11,2,13), (11,18,13), (12,11,27), (13,22,26), (14,6,18), (14,17,9), (15,9,27), (16,3,26), (17,16,27), (18,20,26), (19,0,27), (20,0,13), (20,1,2), (20,22,11), (21,1,8), (21,5,9), (21,6,3), (21,16,7), (22,3,27)]
private theorem wing_g9_23_52_receipt : allocReceiptNext 23 52 611 wing_g9_23_52_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_23_52_actual : GridSpan 23 52 76 (expected 23 52 76) :=
  grid_of_allocReceipt_next (by decide) wing_g9_23_52_receipt
#print axioms wing_g9_23_52_actual
private def wing_g9_24_46_arr : List (ℕ × ℕ × ℕ) := [(0,22,23), (1,5,11), (1,12,3), (1,14,6), (1,17,4), (2,6,13), (2,8,8), (2,10,2), (3,12,24), (4,0,17), (4,20,6), (5,3,11), (5,13,9), (5,14,4), (6,8,11), (6,18,12), (7,0,2), (7,10,12), (7,18,10), (8,12,8), (8,20,10), (8,22,2), (8,23,3), (9,2,22), (9,16,2), (10,16,21), (10,23,2), (11,4,8), (11,8,16), (12,1,11), (12,16,12), (13,11,9), (13,20,8), (13,22,7), (14,11,2), (14,17,7), (14,21,11), (14,22,3), (15,2,13), (15,19,11), (16,14,23), (17,6,18), (17,23,6), (18,9,23), (19,4,24), (20,0,2), (20,10,21), (21,7,2), (21,15,11), (21,20,11), (22,0,14), (22,4,3), (22,6,4), (22,13,2), (23,7,9), (23,14,2), (23,18,13)]
private theorem wing_g9_24_46_receipt : allocReceiptNext 24 46 564 wing_g9_24_46_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_24_46_actual : GridSpan 24 46 71 (expected 24 46 71) :=
  grid_of_allocReceipt_next (by decide) wing_g9_24_46_receipt
#print axioms wing_g9_24_46_actual
end RectangularH3.EarlyTransport46
