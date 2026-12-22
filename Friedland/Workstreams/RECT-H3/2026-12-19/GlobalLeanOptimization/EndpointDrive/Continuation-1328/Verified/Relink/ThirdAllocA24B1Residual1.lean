import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B1Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (135, 1636, [(0,3,68), (1,13,68), (2,20,68), (3,16,68), (4,10,54), (4,16,14), (5,1,15), (5,22,54), (6,8,68), (7,15,68), (8,1,68), (9,4,68), (10,2,54), (10,3,14), (11,7,54), (11,8,15), (12,0,26), (12,18,42), (13,6,42), (13,12,26), (14,5,19), (14,11,19), (14,17,19), (14,23,11), (15,0,16), (15,3,12), (15,12,16), (15,13,12), (15,20,12), (16,9,54), (16,13,14), (17,14,54), (17,15,15), (18,1,18), (18,4,10), (18,8,10), (18,15,10), (18,16,12), (18,23,8), (19,0,68), (20,0,68), (21,0,68), (22,19,54), (22,20,14), (23,4,15), (23,21,54)])
]
theorem allocationsA24B1Residual1_checked :
    allocationsA24B1Residual1.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B1Residual1_checked
end RectangularH3.EarlyTransport46
