import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (119, 1444, [(0,3,60), (1,13,60), (2,20,60), (3,16,60), (4,10,46), (4,16,14), (5,1,15), (5,22,46), (6,8,60), (7,15,60), (8,1,60), (9,4,60), (10,2,46), (10,3,14), (11,7,46), (11,8,15), (12,0,26), (12,18,34), (13,6,34), (13,12,26), (14,0,8), (14,5,11), (14,11,11), (14,12,8), (14,17,11), (14,23,11), (15,0,42), (15,1,2), (15,3,4), (15,4,2), (15,8,2), (15,13,4), (15,20,4), (16,9,46), (16,13,14), (17,14,46), (17,15,15), (18,0,54), (18,15,2), (18,16,4), (19,0,60), (20,0,60), (21,0,60), (22,19,46), (22,20,14), (23,4,15), (23,21,46)])
]
theorem allocationsA24B0Residual1_checked :
    allocationsA24B0Residual1.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual1_checked
end RectangularH3.EarlyTransport46
