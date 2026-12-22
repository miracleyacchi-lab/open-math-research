import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA26B0Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (147, 1928, [(0,23,74), (1,5,74), (2,10,74), (3,17,74), (4,18,74), (5,11,59), (5,18,15), (6,1,16), (6,24,59), (7,3,74), (8,15,74), (9,22,74), (10,1,74), (11,2,59), (11,3,15), (12,4,59), (12,8,16), (13,8,74), (14,0,28), (14,20,46), (15,7,46), (15,13,28), (16,5,30), (16,23,44), (17,6,21), (17,12,21), (17,19,21), (17,25,11), (18,9,59), (18,10,15), (19,14,59), (19,15,16), (20,0,18), (20,3,14), (20,5,14), (20,10,10), (20,13,18), (21,1,12), (21,8,12), (21,15,12), (21,17,14), (21,18,14), (21,25,10), (22,1,70), (22,10,4), (23,3,62), (23,22,12), (24,16,59), (24,17,15), (25,21,59), (25,22,16)])
]
theorem allocationsA26B0Residual3_checked :
    allocationsA26B0Residual3.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA26B0Residual3_checked
end RectangularH3.EarlyTransport46
