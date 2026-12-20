import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B1Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (133, 1612, [(0,3,67), (1,13,67), (2,20,67), (3,16,67), (4,10,53), (4,16,14), (5,1,15), (5,22,53), (6,8,67), (7,15,67), (8,1,67), (9,4,67), (10,2,53), (10,3,14), (11,7,53), (11,8,15), (12,0,26), (12,18,41), (13,6,41), (13,12,26), (14,5,18), (14,11,18), (14,17,18), (14,23,13), (15,0,15), (15,1,4), (15,3,11), (15,12,15), (15,13,11), (15,20,11), (16,9,53), (16,13,14), (17,14,53), (17,15,15), (18,1,24), (18,4,9), (18,8,9), (18,15,9), (18,16,11), (18,23,5), (19,4,67), (20,8,67), (21,15,67), (22,19,53), (22,20,14), (23,4,15), (23,21,53)])
]
theorem allocationsA24B1Residual0_checked :
    allocationsA24B1Residual0.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B1Residual0_checked
end RectangularH3.EarlyTransport46
