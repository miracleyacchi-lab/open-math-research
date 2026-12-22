import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA26B0Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (153, 2006, [(0,23,77), (1,5,77), (2,10,77), (3,17,77), (4,18,77), (5,11,62), (5,18,15), (6,1,16), (6,24,62), (7,3,77), (8,15,77), (9,22,77), (10,1,77), (11,2,62), (11,3,15), (12,4,62), (12,8,16), (13,8,77), (14,0,28), (14,20,49), (15,7,49), (15,13,28), (16,5,30), (16,23,47), (17,6,24), (17,12,24), (17,19,24), (17,25,5), (18,9,62), (18,10,15), (19,14,62), (19,15,16), (20,0,21), (20,3,16), (20,13,21), (20,25,19), (21,1,9), (21,5,17), (21,10,17), (21,17,17), (21,18,17), (22,0,39), (22,1,6), (22,3,2), (22,8,15), (22,15,15), (23,0,62), (23,22,15), (24,16,62), (24,17,15), (25,21,62), (25,22,16)])
]
theorem allocationsA26B0Residual6_checked :
    allocationsA26B0Residual6.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA26B0Residual6_checked
end RectangularH3.EarlyTransport46
