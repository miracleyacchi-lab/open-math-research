import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA26B0Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (151, 1980, [(0,23,76), (1,5,76), (2,10,76), (3,17,76), (4,18,76), (5,11,61), (5,18,15), (6,1,16), (6,24,61), (7,3,76), (8,15,76), (9,22,76), (10,1,76), (11,2,61), (11,3,15), (12,4,61), (12,8,16), (13,8,76), (14,0,28), (14,20,48), (15,7,48), (15,13,28), (16,5,30), (16,23,46), (17,6,23), (17,12,23), (17,19,23), (17,25,7), (18,9,61), (18,10,15), (19,14,61), (19,15,16), (20,0,20), (20,3,16), (20,5,16), (20,10,4), (20,13,20), (21,1,14), (21,8,14), (21,17,16), (21,18,16), (21,25,16), (22,0,50), (22,10,12), (22,15,14), (23,1,62), (23,22,14), (24,16,61), (24,17,15), (25,21,61), (25,22,16)])
]
theorem allocationsA26B0Residual5_checked :
    allocationsA26B0Residual5.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA26B0Residual5_checked
end RectangularH3.EarlyTransport46
