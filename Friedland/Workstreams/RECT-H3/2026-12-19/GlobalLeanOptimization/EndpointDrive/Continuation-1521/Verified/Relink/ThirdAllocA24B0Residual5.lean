import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (127, 1540, [(0,3,64), (1,13,64), (2,20,64), (3,16,64), (4,10,50), (4,16,14), (5,1,15), (5,22,50), (6,8,64), (7,15,64), (8,1,64), (9,4,64), (10,2,50), (10,3,14), (11,7,50), (11,8,15), (12,0,26), (12,18,38), (13,6,38), (13,12,26), (14,0,4), (14,5,15), (14,11,15), (14,17,15), (14,23,15), (15,0,10), (15,1,6), (15,3,8), (15,4,6), (15,8,6), (15,12,12), (15,13,8), (15,20,8), (16,9,50), (16,13,14), (17,14,50), (17,15,15), (18,0,50), (18,15,6), (18,16,8), (19,0,64), (20,0,64), (21,0,64), (22,19,50), (22,20,14), (23,4,15), (23,21,50)])
]
theorem allocationsA24B0Residual5_checked :
    allocationsA24B0Residual5.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual5_checked
end RectangularH3.EarlyTransport46
