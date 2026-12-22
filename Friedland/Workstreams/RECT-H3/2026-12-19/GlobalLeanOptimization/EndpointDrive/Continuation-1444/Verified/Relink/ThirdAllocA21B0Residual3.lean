import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (70, 748, [(0,13,35), (1,18,36), (2,6,35), (3,0,29), (3,2,7), (4,14,36), (5,8,35), (6,11,36), (7,16,35), (8,5,29), (8,7,7), (9,19,36), (10,1,35), (11,10,29), (11,13,7), (12,3,36), (13,4,3), (13,7,16), (13,17,4), (13,18,8), (13,20,4), (14,1,5), (14,3,2), (14,4,2), (14,6,2), (14,8,2), (14,9,4), (14,11,2), (14,12,4), (14,13,9), (14,16,2), (14,19,2), (15,4,33), (15,14,2), (16,15,29), (16,18,7), (17,9,36), (18,12,35), (19,2,22), (19,7,14), (20,13,36)])
]
theorem allocationsA21B0Residual3_checked :
    allocationsA21B0Residual3.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual3_checked
end RectangularH3.EarlyTransport46
