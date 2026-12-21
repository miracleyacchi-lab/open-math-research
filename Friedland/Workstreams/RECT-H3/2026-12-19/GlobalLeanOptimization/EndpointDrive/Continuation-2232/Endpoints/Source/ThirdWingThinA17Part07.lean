import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_64_arr : List (ℕ × ℕ × ℕ) := [(0,4,10), (0,6,2), (0,7,2), (0,11,18), (1,0,2), (1,8,31), (2,1,2), (2,7,5), (2,12,25), (3,9,3), (3,10,16), (3,12,3), (3,13,4), (3,14,7), (4,1,2), (4,3,27), (4,11,2), (4,16,2), (5,3,5), (5,9,25), (5,14,2), (6,0,10), (6,1,14), (6,2,6), (6,16,3), (7,5,33), (8,0,28), (8,3,4), (9,6,3), (9,8,10), (9,11,11), (9,14,9), (10,0,4), (10,5,2), (10,8,6), (10,14,21), (11,2,3), (11,6,29), (12,2,3), (12,4,10), (12,15,20), (13,1,20), (13,7,11), (13,11,2), (14,5,21), (14,9,9), (14,13,2), (15,3,3), (15,4,22), (15,11,5), (15,12,3), (16,2,33)]
private theorem wing_thin_17_64_receipt : allocReceiptNext 17 64 555 wing_thin_17_64_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_64_actual : GridSpan 17 64 82 (expected 17 64 82) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_64_receipt
#print axioms wing_thin_17_64_actual
end RectangularH3.EarlyTransport46
