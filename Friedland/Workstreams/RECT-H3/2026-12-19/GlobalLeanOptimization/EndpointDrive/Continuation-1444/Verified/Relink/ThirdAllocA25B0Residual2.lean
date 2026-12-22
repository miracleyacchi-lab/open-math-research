import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA25B0Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (101, 1278, [(0,14,51), (1,18,51), (2,19,51), (3,20,51), (4,21,51), (5,22,51), (6,11,46), (6,23,5), (7,15,37), (7,23,14), (8,1,37), (8,2,15), (9,7,51), (10,4,46), (10,13,5), (11,2,44), (11,6,7), (12,6,10), (12,23,41), (13,6,27), (13,17,24), (14,0,12), (14,13,39), (15,3,37), (15,4,14), (16,5,37), (16,6,15), (17,9,25), (17,19,23), (17,20,3), (18,7,5), (18,21,23), (18,22,23), (19,7,5), (19,14,23), (19,18,23), (20,0,30), (20,7,13), (20,8,2), (20,16,2), (20,17,2), (20,24,2), (21,2,31), (21,20,20), (22,0,51), (23,10,37), (23,11,14), (24,12,37), (24,13,15)])
]
theorem allocationsA25B0Residual2_checked :
    allocationsA25B0Residual2.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA25B0Residual2_checked
end RectangularH3.EarlyTransport46
