import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (123, 1492, [(0,3,62), (1,13,62), (2,20,62), (3,16,62), (4,10,48), (4,16,14), (5,1,15), (5,22,48), (6,8,62), (7,15,62), (8,1,62), (9,4,62), (10,2,48), (10,3,14), (11,7,48), (11,8,15), (12,0,26), (12,18,36), (13,6,36), (13,12,26), (14,0,10), (14,5,13), (14,11,13), (14,17,13), (14,23,13), (15,0,22), (15,1,4), (15,3,6), (15,4,4), (15,8,4), (15,12,10), (15,13,6), (15,20,6), (16,9,48), (16,13,14), (17,14,48), (17,15,15), (18,0,52), (18,15,4), (18,16,6), (19,0,62), (20,0,62), (21,0,62), (22,19,48), (22,20,14), (23,4,15), (23,21,48)])
]
theorem allocationsA24B0Residual3_checked :
    allocationsA24B0Residual3.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual3_checked
end RectangularH3.EarlyTransport46
