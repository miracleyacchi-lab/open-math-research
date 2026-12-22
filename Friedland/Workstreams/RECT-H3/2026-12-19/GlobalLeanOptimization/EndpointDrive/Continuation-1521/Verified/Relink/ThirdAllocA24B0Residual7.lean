import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual7 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (131, 1588, [(0,3,66), (1,13,66), (2,20,66), (3,16,66), (4,10,52), (4,16,14), (5,1,15), (5,22,52), (6,8,66), (7,15,66), (8,1,66), (9,4,66), (10,2,52), (10,3,14), (11,7,52), (11,8,15), (12,0,26), (12,18,40), (13,6,40), (13,12,26), (14,5,17), (14,11,17), (14,17,17), (14,23,15), (15,0,14), (15,1,8), (15,3,10), (15,12,14), (15,13,10), (15,20,10), (16,9,52), (16,13,14), (17,14,52), (17,15,15), (18,1,30), (18,4,8), (18,8,8), (18,15,8), (18,16,10), (18,23,2), (19,3,66), (20,4,66), (21,8,66), (22,19,52), (22,20,14), (23,4,15), (23,21,52)])
]
theorem allocationsA24B0Residual7_checked :
    allocationsA24B0Residual7.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual7_checked
end RectangularH3.EarlyTransport46
