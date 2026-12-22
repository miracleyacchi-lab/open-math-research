import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA19B1Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (129, 1238, [(0,5,65), (1,4,65), (2,14,65), (3,9,65), (4,16,65), (5,11,54), (5,17,11), (6,1,54), (6,2,12), (7,17,65), (8,2,65), (9,0,20), (9,13,45), (10,5,20), (10,7,45), (11,3,54), (11,4,11), (12,8,54), (12,9,12), (13,6,25), (13,16,19), (13,17,21), (14,0,11), (14,12,27), (14,18,27), (15,4,21), (15,5,23), (15,14,21), (16,0,14), (16,2,30), (16,6,2), (16,9,19), (17,10,54), (17,14,11), (18,15,54), (18,16,12)])
]
theorem allocationsA19B1Residual3_checked :
    allocationsA19B1Residual3.all (fun x => decide (allocReceiptNext 19 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA19B1Residual3_checked
end RectangularH3.EarlyTransport46
