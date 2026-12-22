import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA26B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (143, 1876, [(0,23,72), (1,5,72), (2,10,72), (3,17,72), (4,18,72), (5,11,57), (5,18,15), (6,1,16), (6,24,57), (7,3,72), (8,15,72), (9,22,72), (10,1,72), (11,2,57), (11,3,15), (12,4,57), (12,8,16), (13,8,72), (14,0,28), (14,20,44), (15,7,44), (15,13,28), (16,5,30), (16,23,42), (17,6,19), (17,12,19), (17,19,19), (17,25,15), (18,9,57), (18,10,15), (19,14,57), (19,15,16), (20,0,16), (20,3,12), (20,5,12), (20,10,12), (20,13,16), (20,17,4), (21,1,28), (21,8,10), (21,15,10), (21,17,8), (21,18,12), (21,25,4), (22,3,72), (23,5,62), (23,22,10), (24,16,57), (24,17,15), (25,21,57), (25,22,16)])
]
theorem allocationsA26B0Residual1_checked :
    allocationsA26B0Residual1.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA26B0Residual1_checked
end RectangularH3.EarlyTransport46
