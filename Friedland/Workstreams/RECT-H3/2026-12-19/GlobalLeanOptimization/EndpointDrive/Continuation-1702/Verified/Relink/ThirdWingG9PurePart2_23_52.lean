import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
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
end RectangularH3.EarlyTransport46
