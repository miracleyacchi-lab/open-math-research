import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA25B0Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (104, 1316, [(0,12,52), (1,3,53), (2,6,52), (3,0,44), (3,2,9), (4,9,53), (5,14,52), (6,5,44), (6,8,9), (7,17,53), (8,20,52), (9,11,44), (9,13,9), (10,23,53), (11,2,52), (12,1,28), (12,15,14), (12,18,11), (13,4,14), (13,7,10), (13,21,14), (13,24,14), (14,16,44), (14,19,9), (15,10,14), (15,13,35), (15,20,4), (16,3,5), (16,6,12), (16,12,12), (16,14,12), (16,23,11), (17,2,9), (17,22,44), (18,0,2), (18,2,2), (18,3,6), (18,5,2), (18,7,4), (18,8,2), (18,9,11), (18,11,3), (18,17,11), (18,20,8), (18,22,2), (19,0,47), (19,16,2), (19,18,3), (20,8,35), (20,13,18), (21,0,51), (21,19,2), (22,1,52), (23,1,18), (23,19,35), (24,1,53)])
]
theorem allocationsA25B0Residual5_checked :
    allocationsA25B0Residual5.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA25B0Residual5_checked
end RectangularH3.EarlyTransport46
