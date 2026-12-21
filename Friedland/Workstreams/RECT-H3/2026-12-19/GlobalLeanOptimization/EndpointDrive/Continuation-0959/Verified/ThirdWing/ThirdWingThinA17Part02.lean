import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_17_39_arr : List (ℕ × ℕ × ℕ) := [(0,3,6), (0,4,4), (0,5,2), (0,11,8), (1,9,13), (1,12,7), (2,1,18), (2,13,2), (3,5,3), (3,13,15), (3,14,2), (4,3,16), (4,6,2), (4,15,2), (5,7,18), (5,8,2), (6,1,2), (6,4,3), (6,11,12), (6,12,3), (7,2,10), (7,4,10), (8,6,2), (8,7,4), (8,10,12), (8,14,2), (9,8,2), (9,14,18), (10,5,20), (11,1,2), (11,9,18), (12,2,20), (13,2,2), (13,8,18), (14,6,18), (14,11,2), (15,0,3), (15,10,5), (15,12,6), (15,13,6), (16,4,11), (16,15,10)]
private theorem wing_thin_17_39_receipt : allocReceiptNext 17 39 341 wing_thin_17_39_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_39_actual : GridSpan 17 39 57 (expected 17 39 57) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_39_receipt
#print axioms wing_thin_17_39_actual
private def wing_thin_17_50_arr : List (ℕ × ℕ × ℕ) := [(0,5,20), (0,13,5), (1,3,23), (1,13,3), (2,0,4), (2,8,17), (2,9,2), (2,11,2), (3,1,8), (3,7,18), (4,3,2), (4,14,21), (4,16,2), (5,0,3), (5,4,4), (5,9,7), (5,12,8), (5,13,4), (6,1,2), (6,9,20), (6,13,4), (7,0,8), (7,15,17), (8,0,22), (8,7,4), (9,5,4), (9,7,18), (9,14,3), (10,2,4), (10,4,15), (10,6,3), (10,8,4), (11,0,2), (11,7,4), (11,14,20), (12,2,20), (12,9,5), (13,1,21), (13,12,5), (14,12,21), (14,13,4), (15,4,14), (15,10,12), (16,2,13), (16,3,6), (16,15,7)]
private theorem wing_thin_17_50_receipt : allocReceiptNext 17 50 435 wing_thin_17_50_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_50_actual : GridSpan 17 50 68 (expected 17 50 68) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_50_receipt
#print axioms wing_thin_17_50_actual
private def wing_thin_17_51_arr : List (ℕ × ℕ × ℕ) := [(0,2,3), (0,6,21), (0,15,2), (1,7,2), (1,11,4), (1,14,20), (2,8,5), (2,14,21), (3,2,10), (3,7,4), (3,12,12), (4,3,10), (4,13,16), (5,1,21), (5,16,5), (6,4,21), (6,12,5), (7,0,4), (7,5,14), (7,9,4), (7,10,4), (8,4,3), (8,6,3), (8,16,21), (9,2,3), (9,8,2), (9,11,21), (10,4,6), (10,12,16), (10,15,4), (11,0,2), (11,3,21), (11,8,3), (12,2,17), (12,7,4), (12,8,3), (12,11,2), (13,5,3), (13,7,23), (14,3,2), (14,5,2), (14,6,6), (14,10,4), (14,13,12), (15,1,7), (15,9,4), (15,10,12), (15,11,3), (16,8,10), (16,13,3), (16,15,14)]
private theorem wing_thin_17_51_receipt : allocReceiptNext 17 51 444 wing_thin_17_51_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_17_51_actual : GridSpan 17 51 69 (expected 17 51 69) :=
  grid_of_allocReceipt_next (by decide) wing_thin_17_51_receipt
#print axioms wing_thin_17_51_actual
end RectangularH3.EarlyTransport46
