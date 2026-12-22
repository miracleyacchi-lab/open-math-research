import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA26B0Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (149, 1954, [(0,23,75), (1,5,75), (2,10,75), (3,17,75), (4,18,75), (5,11,60), (5,18,15), (6,1,16), (6,24,60), (7,3,75), (8,15,75), (9,22,75), (10,1,75), (11,2,60), (11,3,15), (12,4,60), (12,8,16), (13,8,75), (14,0,28), (14,20,47), (15,7,47), (15,13,28), (16,5,30), (16,23,45), (17,6,22), (17,12,22), (17,19,22), (17,25,9), (18,9,60), (18,10,15), (19,14,60), (19,15,16), (20,0,19), (20,3,15), (20,5,15), (20,10,7), (20,13,19), (21,1,13), (21,8,13), (21,15,13), (21,17,15), (21,18,15), (21,25,6), (22,1,60), (22,10,8), (22,25,7), (23,3,62), (23,22,13), (24,16,60), (24,17,15), (25,21,60), (25,22,16)])
]
theorem allocationsA26B0Residual4_checked :
    allocationsA26B0Residual4.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA26B0Residual4_checked
end RectangularH3.EarlyTransport46
