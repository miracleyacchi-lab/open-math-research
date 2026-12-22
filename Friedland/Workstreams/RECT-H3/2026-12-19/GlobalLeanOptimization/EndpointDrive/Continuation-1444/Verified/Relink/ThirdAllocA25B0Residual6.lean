import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA25B0Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (105, 1328, [(0,14,53), (1,18,53), (2,19,53), (3,20,53), (4,21,53), (5,22,53), (6,11,50), (6,23,3), (7,15,39), (7,23,14), (8,1,39), (8,2,15), (9,7,53), (10,4,50), (10,13,3), (11,2,48), (11,6,5), (12,6,6), (12,23,47), (13,6,37), (13,17,16), (14,0,8), (14,13,45), (15,3,39), (15,4,14), (16,5,39), (16,6,15), (17,9,27), (17,19,24), (17,20,2), (18,7,3), (18,21,25), (18,22,25), (19,7,3), (19,14,25), (19,18,25), (20,0,19), (20,7,19), (20,8,2), (20,16,2), (20,17,11), (21,0,21), (21,8,2), (21,16,2), (21,19,2), (21,20,23), (21,24,3), (22,7,53), (23,10,39), (23,11,14), (24,12,39), (24,13,15)])
]
theorem allocationsA25B0Residual6_checked :
    allocationsA25B0Residual6.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA25B0Residual6_checked
end RectangularH3.EarlyTransport46
