import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_g9_18_40_arr : List (ℕ × ℕ × ℕ) := [(0,11,17), (0,16,3), (1,4,8), (1,5,13), (2,0,2), (2,16,18), (3,0,14), (3,6,7), (4,15,20), (5,1,12), (5,11,9), (6,0,18), (6,3,2), (7,1,5), (7,13,9), (7,15,7), (8,3,13), (8,11,8), (9,0,2), (9,6,3), (9,14,13), (9,17,2), (10,2,2), (10,12,16), (10,13,3), (11,6,2), (11,9,13), (11,13,5), (12,9,21), (13,2,20), (14,4,6), (14,6,15), (15,9,2), (15,10,18), (16,2,5), (16,4,3), (16,6,3), (16,7,7), (16,13,3), (17,4,11), (17,7,2), (17,8,6), (17,11,2)]
private theorem wing_g9_18_40_receipt : allocReceiptNext 18 40 370 wing_g9_18_40_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_18_40_actual : GridSpan 18 40 59 (expected 18 40 59) :=
  grid_of_allocReceipt_next (by decide) wing_g9_18_40_receipt
#print axioms wing_g9_18_40_actual
private def wing_g9_19_23_arr : List (ℕ × ℕ × ℕ) := [(0,3,11), (1,8,12), (2,7,12), (3,12,12), (4,12,6), (4,15,6), (5,10,6), (5,13,6), (6,2,12), (7,3,6), (7,18,6), (8,5,6), (8,10,6), (9,4,6), (9,16,6), (10,9,6), (10,14,6), (11,0,12), (12,3,6), (12,17,6), (13,0,12), (14,0,12), (15,1,12), (16,6,6), (16,11,6), (17,1,4), (17,2,8), (18,16,12)]
private theorem wing_g9_19_23_receipt : allocReceiptNext 19 23 227 wing_g9_19_23_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_19_23_actual : GridSpan 19 23 43 (expected 19 23 43) :=
  grid_of_allocReceipt_next (by decide) wing_g9_19_23_receipt
#print axioms wing_g9_19_23_actual
private def wing_g9_19_61_arr : List (ℕ × ℕ × ℕ) := [(0,3,17), (0,6,2), (0,10,6), (0,12,2), (0,15,4), (1,6,2), (1,7,24), (1,8,2), (1,10,3), (2,8,31), (3,1,25), (3,7,4), (3,12,2), (4,0,12), (4,11,19), (5,8,24), (5,12,7), (6,1,10), (6,4,5), (6,10,7), (6,13,7), (6,15,2), (7,4,2), (7,6,24), (7,16,5), (8,6,6), (8,12,3), (8,14,19), (8,17,3), (9,1,3), (9,15,12), (9,16,17), (10,2,24), (10,6,3), (10,12,2), (10,17,2), (11,4,24), (11,7,4), (11,14,3), (12,4,17), (12,7,9), (12,15,3), (12,16,2), (13,3,21), (13,10,2), (13,12,8), (14,13,31), (15,11,31), (16,2,31), (17,4,3), (17,5,21), (17,13,3), (17,15,4), (18,3,3), (18,12,7), (18,17,22)]
private theorem wing_g9_19_61_receipt : allocReceiptNext 19 61 591 wing_g9_19_61_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_g9_19_61_actual : GridSpan 19 61 81 (expected 19 61 81) :=
  grid_of_allocReceipt_next (by decide) wing_g9_19_61_receipt
#print axioms wing_g9_19_61_actual
end RectangularH3.EarlyTransport46
