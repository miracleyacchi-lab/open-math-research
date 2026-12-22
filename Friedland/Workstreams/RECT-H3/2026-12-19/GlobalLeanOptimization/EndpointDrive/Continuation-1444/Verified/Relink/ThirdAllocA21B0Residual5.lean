import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (72, 769, [(0,13,36), (1,18,37), (2,6,36), (3,0,30), (3,2,7), (4,14,37), (5,8,36), (6,11,37), (7,16,36), (8,5,30), (8,7,7), (9,19,37), (10,1,36), (11,10,30), (11,13,7), (12,3,37), (13,7,18), (13,17,5), (13,18,9), (13,20,4), (14,1,3), (14,4,5), (14,6,3), (14,8,3), (14,9,5), (14,12,5), (14,13,10), (14,16,3), (15,3,2), (15,4,26), (15,11,2), (15,14,2), (15,19,2), (15,20,2), (16,15,30), (16,18,7), (17,13,37), (18,0,36), (19,2,23), (19,7,14), (20,18,37)])
]
theorem allocationsA21B0Residual5_checked :
    allocationsA21B0Residual5.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual5_checked
end RectangularH3.EarlyTransport46
