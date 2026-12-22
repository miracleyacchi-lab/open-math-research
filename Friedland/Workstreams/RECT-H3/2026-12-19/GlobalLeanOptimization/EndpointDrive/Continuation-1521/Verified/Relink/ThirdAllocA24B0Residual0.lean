import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (71, 866, [(0,8,36), (1,9,36), (2,13,36), (3,14,36), (4,15,36), (5,16,36), (6,17,36), (7,18,36), (8,19,36), (9,20,36), (10,1,13), (10,22,23), (11,2,23), (11,3,14), (12,21,36), (13,10,36), (14,1,20), (14,5,16), (15,3,18), (15,7,18), (16,0,12), (16,12,12), (16,18,10), (16,19,2), (17,8,10), (17,9,6), (17,20,10), (17,21,10), (18,10,10), (18,13,10), (18,14,10), (18,15,6), (19,0,4), (19,5,4), (19,9,4), (19,15,4), (19,16,10), (19,17,10), (20,0,28), (20,19,8), (21,0,36), (22,4,23), (22,5,13), (23,6,23), (23,7,14)])
]
theorem allocationsA24B0Residual0_checked :
    allocationsA24B0Residual0.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual0_checked
end RectangularH3.EarlyTransport46
