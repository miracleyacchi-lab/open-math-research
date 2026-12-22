import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (67, 716, [(0,8,34), (1,12,34), (2,13,34), (3,14,34), (4,15,34), (5,16,34), (6,17,34), (7,18,34), (8,1,21), (8,5,13), (9,1,12), (9,19,22), (10,2,22), (10,3,13), (11,9,34), (12,3,19), (12,7,15), (13,0,13), (13,11,13), (13,15,8), (14,8,2), (14,16,11), (14,17,11), (14,18,10), (15,9,11), (15,12,11), (15,13,10), (15,14,2), (16,5,8), (16,7,4), (16,8,9), (16,14,9), (16,15,2), (16,18,2), (17,0,22), (17,2,2), (17,4,2), (17,6,2), (17,13,2), (17,15,2), (17,19,2), (18,2,34), (19,4,22), (19,5,12), (20,6,22), (20,7,13)])
]
theorem allocationsA21B0Residual0_checked :
    allocationsA21B0Residual0.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual0_checked
end RectangularH3.EarlyTransport46
