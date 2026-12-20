import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA26B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (141, 1850, [(0,23,71), (1,5,71), (2,10,71), (3,17,71), (4,18,71), (5,11,56), (5,18,15), (6,1,16), (6,24,56), (7,3,71), (8,15,71), (9,22,71), (10,1,71), (11,2,56), (11,3,15), (12,4,56), (12,8,16), (13,8,71), (14,0,28), (14,20,43), (15,7,43), (15,13,28), (16,5,30), (16,23,41), (17,6,18), (17,12,18), (17,19,18), (17,25,17), (18,9,56), (18,10,15), (19,14,56), (19,15,16), (20,0,15), (20,3,11), (20,5,11), (20,10,11), (20,13,15), (20,17,8), (21,0,28), (21,1,9), (21,8,9), (21,15,9), (21,17,3), (21,18,11), (21,25,2), (22,1,71), (23,3,62), (23,22,9), (24,16,56), (24,17,15), (25,21,56), (25,22,16)])
]
theorem allocationsA26B0Residual0_checked :
    allocationsA26B0Residual0.all (fun x => decide (allocReceiptNext 26 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA26B0Residual0_checked
end RectangularH3.EarlyTransport46
