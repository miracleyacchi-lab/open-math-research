import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (121, 1468, [(0,3,61), (1,13,61), (2,20,61), (3,16,61), (4,10,47), (4,16,14), (5,1,15), (5,22,47), (6,8,61), (7,15,61), (8,1,61), (9,4,61), (10,2,47), (10,3,14), (11,7,47), (11,8,15), (12,0,26), (12,18,35), (13,6,35), (13,12,26), (14,0,9), (14,5,12), (14,11,12), (14,12,4), (14,17,12), (14,23,12), (15,0,32), (15,1,3), (15,3,5), (15,4,3), (15,8,3), (15,12,5), (15,13,5), (15,20,5), (16,9,47), (16,13,14), (17,14,47), (17,15,15), (18,1,53), (18,15,3), (18,16,5), (19,0,61), (20,0,61), (21,0,61), (22,19,47), (22,20,14), (23,4,15), (23,21,47)])
]
theorem allocationsA24B0Residual2_checked :
    allocationsA24B0Residual2.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual2_checked
end RectangularH3.EarlyTransport46
