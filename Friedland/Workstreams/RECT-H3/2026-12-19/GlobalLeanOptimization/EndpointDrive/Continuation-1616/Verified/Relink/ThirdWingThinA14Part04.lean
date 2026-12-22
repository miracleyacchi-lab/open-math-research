import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_14_64_arr : List (ℕ × ℕ × ℕ) := [(0,6,23), (0,12,9), (1,7,33), (2,1,30), (2,5,2), (3,1,5), (3,2,25), (3,6,3), (4,0,12), (4,1,2), (4,3,2), (4,6,11), (4,8,4), (4,11,2), (5,4,13), (5,8,19), (6,0,8), (6,3,16), (6,13,9), (7,12,33), (8,4,8), (8,5,22), (8,6,2), (9,0,6), (9,11,27), (10,8,33), (11,0,16), (11,5,16), (12,2,3), (12,3,5), (12,5,4), (12,9,21), (13,5,8), (13,10,25)]
private theorem wing_thin_14_64_receipt : allocReceiptNext 14 64 457 wing_thin_14_64_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_14_64_actual : GridSpan 14 64 79 (expected 14 64 79) :=
  grid_of_allocReceipt_next (by decide) wing_thin_14_64_receipt
#print axioms wing_thin_14_64_actual
end RectangularH3.EarlyTransport46
