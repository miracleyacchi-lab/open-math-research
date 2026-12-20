import ThirdGridReceiptBridgeNext
import Mathlib.Tactic.FinCases
namespace RectangularH3.EarlyTransport46

def g9Pure13_90RowsNext : List (ℕ × ℕ × ℕ) := [(0,9,45),(1,0,41),(1,3,5),(2,4,44),(2,10,2),(3,5,2),(3,10,43),(4,6,41),(4,9,5),(5,8,26),(5,12,20),(6,2,26),(6,11,19),(7,3,36),(7,9,10),(8,1,5),(8,4,2),(8,5,24),(8,7,2),(8,11,7),(8,12,6),(9,1,45),(10,1,34),(10,4,12),(11,7,34),(11,10,12),(12,1,39),(12,9,7)]
def g9Pure13_91RowsNext : List (ℕ × ℕ × ℕ) := [(0,2,26),(0,4,20),(1,0,32),(1,8,14),(2,0,8),(2,8,6),(2,9,12),(2,12,20),(3,7,38),(3,11,8),(4,1,38),(4,2,9),(5,0,46),(6,0,46),(7,6,38),(7,10,8),(8,3,38),(8,11,9),(9,0,46),(10,0,46),(11,2,16),(11,10,30),(12,5,16),(12,9,10),(12,11,21)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem g9Pure13_90_receipt_next : allocReceiptNext 13 90 594 g9Pure13_90RowsNext := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem g9Pure13_91_receipt_next : allocReceiptNext 13 91 601 g9Pure13_91RowsNext := by
  unfold allocReceiptNext
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro g
    fin_cases g <;> decide +kernel

theorem g9Pure13_90_actual_grid_next : GridSpan 13 90 104 (expected 13 90 104) :=
  grid_of_allocReceipt_next (by decide) g9Pure13_90_receipt_next
theorem g9Pure13_91_actual_grid_next : GridSpan 13 91 105 (expected 13 91 105) :=
  grid_of_allocReceipt_next (by decide) g9Pure13_91_receipt_next

#print axioms g9Pure13_90_actual_grid_next
#print axioms g9Pure13_91_actual_grid_next
end RectangularH3.EarlyTransport46
