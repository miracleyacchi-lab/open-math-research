import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA26B0Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (145, 1902, [(0,23,73), (1,5,73), (2,10,73), (3,17,73), (4,18,73), (5,11,58), (5,18,15), (6,1,16), (6,24,58), (7,3,73), (8,15,73), (9,22,73), (10,1,73), (11,2,58), (11,3,15), (12,4,58), (12,8,16), (13,8,73), (14,0,28), (14,20,45), (15,7,45), (15,13,28), (16,5,30), (16,23,43), (17,6,20), (17,12,20), (17,19,20), (17,25,13), (18,9,58), (18,10,15), (19,14,58), (19,15,16), (20,0,17), (20,3,13), (20,5,13), (20,10,13), (20,13,17), (21,1,18), (21,8,11), (21,15,11), (21,17,13), (21,18,13), (21,25,7), (22,0,73), (23,1,62), (23,22,11), (24,16,58), (24,17,15), (25,21,58), (25,22,16)])
]
theorem allocationsA26B0Residual2_checked :
    allocationsA26B0Residual2.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA26B0Residual2_checked
end RectangularH3.EarlyTransport46
