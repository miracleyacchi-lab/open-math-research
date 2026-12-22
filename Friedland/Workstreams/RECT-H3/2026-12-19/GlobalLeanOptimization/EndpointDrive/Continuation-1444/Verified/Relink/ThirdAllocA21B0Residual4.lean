import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (71, 758, [(0,8,36), (1,12,36), (2,13,36), (3,14,36), (4,15,36), (5,16,36), (6,17,36), (7,18,36), (8,1,25), (8,5,11), (9,1,12), (9,19,24), (10,2,24), (10,3,13), (11,9,36), (12,3,23), (12,7,13), (13,15,13), (13,16,13), (13,17,10), (14,0,15), (14,11,8), (14,18,13), (15,5,14), (15,8,13), (15,9,9), (16,12,13), (16,13,13), (16,14,10), (17,0,4), (17,2,2), (17,4,2), (17,6,2), (17,7,10), (17,9,4), (17,11,7), (17,14,3), (17,19,2), (18,1,33), (18,17,3), (19,4,24), (19,5,12), (20,6,24), (20,7,13)])
]
theorem allocationsA21B0Residual4_checked :
    allocationsA21B0Residual4.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual4_checked
end RectangularH3.EarlyTransport46
