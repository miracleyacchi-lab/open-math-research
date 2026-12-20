import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
private def wing_thin_15_43_arr : List (ℕ × ℕ × ℕ) := [(0,5,19), (0,12,3), (1,4,2), (1,7,2), (1,8,6), (1,12,4), (1,13,8), (2,0,2), (2,1,17), (2,7,3), (3,5,2), (3,11,6), (3,13,14), (4,6,3), (4,11,19), (5,0,6), (5,4,2), (5,10,14), (6,5,2), (6,12,20), (7,2,3), (7,4,3), (7,10,14), (7,12,2), (8,2,13), (8,4,4), (8,5,2), (8,11,3), (9,3,22), (10,8,22), (11,1,5), (11,2,2), (11,4,3), (11,6,3), (11,7,9), (12,6,22), (13,1,3), (13,2,5), (13,3,3), (13,4,7), (13,7,4), (14,5,3), (14,7,3), (14,9,14), (14,13,3)]
private theorem wing_thin_15_43_receipt : allocReceiptNext 15 43 331 wing_thin_15_43_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_43_actual : GridSpan 15 43 59 (expected 15 43 59) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_43_receipt
#print axioms wing_thin_15_43_actual
private def wing_thin_15_44_arr : List (ℕ × ℕ × ℕ) := [(0,7,22), (1,5,10), (1,11,2), (1,12,11), (2,0,19), (2,11,3), (3,2,3), (3,6,6), (3,10,4), (3,12,10), (4,2,4), (4,9,12), (4,12,5), (4,13,2), (5,0,4), (5,1,3), (5,3,15), (6,11,23), (7,1,12), (7,10,4), (7,13,6), (8,0,5), (8,1,4), (8,4,6), (8,13,5), (8,14,3), (9,8,23), (10,0,2), (10,5,12), (10,8,5), (10,13,3), (11,5,23), (12,0,2), (12,2,2), (12,7,14), (12,11,4), (13,2,3), (13,3,3), (13,6,5), (13,10,12), (14,2,23)]
private theorem wing_thin_15_44_receipt : allocReceiptNext 15 44 339 wing_thin_15_44_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_44_actual : GridSpan 15 44 60 (expected 15 44 60) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_44_receipt
#print axioms wing_thin_15_44_actual
private def wing_thin_15_45_arr : List (ℕ × ℕ × ℕ) := [(0,5,3), (0,6,2), (0,9,18), (1,0,5), (1,5,9), (1,6,9), (2,4,3), (2,5,18), (2,12,2), (3,6,4), (3,12,19), (4,13,23), (5,2,23), (6,1,15), (6,4,5), (6,10,3), (7,3,15), (7,6,3), (7,9,3), (7,12,3), (8,0,2), (8,4,18), (8,12,3), (9,2,20), (9,13,3), (10,7,2), (10,8,8), (10,9,9), (10,13,4), (11,4,2), (11,7,21), (12,4,2), (12,7,18), (12,9,3), (13,0,8), (13,2,3), (13,11,12), (14,6,4), (14,9,3), (14,10,14), (14,11,3)]
private theorem wing_thin_15_45_receipt : allocReceiptNext 15 45 347 wing_thin_15_45_arr := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel
theorem wing_thin_15_45_actual : GridSpan 15 45 61 (expected 15 45 61) :=
  grid_of_allocReceipt_next (by decide) wing_thin_15_45_receipt
#print axioms wing_thin_15_45_actual
end RectangularH3.EarlyTransport46
