import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA12B6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (92, 560, [(0,4,46), (1,0,41), (1,3,6), (2,7,47), (3,1,46), (4,6,41), (4,9,6), (5,3,47), (6,8,29), (6,11,17), (7,3,12), (7,10,35), (8,2,29), (8,5,18), (9,0,3), (9,4,27), (9,7,4), (9,11,12), (10,1,12), (10,9,35), (11,1,3), (11,3,2), (11,5,11), (11,6,3), (11,7,22), (11,9,3), (11,10,3)])]

theorem allocationsA12B6_checked :
    allocationsA12B6.all (fun x => decide (allocReceiptNext 12 x.1 x.2.1 x.2.2)) = true := by
  decide +kernel

theorem allocationsA12B6_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA12B6) : allocReceiptNext 12 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA12B6_checked _ h)

#print axioms allocationsA12B6_receipt
end RectangularH3.EarlyTransport46
