import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (69, 737, [(0,8,35), (1,12,35), (2,13,35), (3,14,35), (4,15,35), (5,16,35), (6,17,35), (7,18,35), (8,1,23), (8,5,12), (9,1,12), (9,19,23), (10,2,23), (10,3,13), (11,9,35), (12,3,21), (12,7,14), (13,15,12), (13,16,12), (13,17,11), (14,0,14), (14,11,9), (14,18,12), (15,8,12), (15,9,12), (15,12,11), (16,5,11), (16,13,12), (16,14,12), (17,1,13), (17,2,2), (17,4,2), (17,6,2), (17,7,7), (17,11,5), (17,12,2), (17,19,2), (18,2,33), (18,17,2), (19,4,23), (19,5,12), (20,6,23), (20,7,13)])
]
theorem allocationsA21B0Residual2_checked :
    allocationsA21B0Residual2.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual2_checked
end RectangularH3.EarlyTransport46
