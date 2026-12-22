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
end RectangularH3.EarlyTransport46
