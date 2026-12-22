import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual7 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (89, 1038, [(0,17,45), (1,18,45), (2,19,45), (3,20,45), (4,6,45), (5,11,38), (5,21,7), (6,14,32), (6,21,13), (7,1,32), (7,2,14), (8,4,38), (8,13,7), (9,2,36), (9,21,9), (10,9,36), (10,13,9), (11,0,2), (11,16,21), (11,21,22), (12,8,21), (12,17,19), (12,18,5), (13,0,7), (13,19,19), (13,20,19), (14,3,32), (14,4,13), (15,5,32), (15,9,14), (16,6,19), (16,13,20), (16,18,6), (17,0,12), (17,2,33), (18,0,45), (19,0,37), (19,18,8), (20,0,45), (21,10,32), (21,11,13), (22,12,32), (22,13,14)])
]
theorem allocationsA23B0Residual7_checked :
    allocationsA23B0Residual7.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual7_checked
end RectangularH3.EarlyTransport46
