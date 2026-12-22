import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual7 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (74, 790, [(0,13,37), (1,18,38), (2,6,37), (3,0,31), (3,2,7), (4,14,38), (5,8,37), (6,11,38), (7,16,37), (8,5,31), (8,7,7), (9,19,38), (10,1,37), (11,10,31), (11,13,7), (12,3,38), (13,7,20), (13,17,5), (13,18,10), (13,20,2), (14,1,2), (14,4,6), (14,9,6), (14,12,6), (14,13,11), (14,16,3), (14,20,4), (15,1,2), (15,3,3), (15,4,13), (15,6,4), (15,8,4), (15,11,3), (15,14,3), (15,17,2), (15,19,3), (16,15,31), (16,18,7), (17,13,36), (17,16,2), (18,0,37), (19,2,24), (19,7,14), (20,1,38)])
]
theorem allocationsA21B0Residual7_checked :
    allocationsA21B0Residual7.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual7_checked
end RectangularH3.EarlyTransport46
