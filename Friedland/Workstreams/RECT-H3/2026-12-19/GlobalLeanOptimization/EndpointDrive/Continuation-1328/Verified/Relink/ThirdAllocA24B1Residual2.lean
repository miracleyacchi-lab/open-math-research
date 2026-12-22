import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B1Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (137, 1660, [(0,3,69), (1,13,69), (2,20,69), (3,16,69), (4,10,55), (4,16,14), (5,1,15), (5,22,55), (6,8,69), (7,15,69), (8,1,69), (9,4,69), (10,2,55), (10,3,14), (11,7,55), (11,8,15), (12,0,26), (12,18,43), (13,6,43), (13,12,26), (14,5,20), (14,11,20), (14,17,20), (14,23,9), (15,0,17), (15,3,13), (15,12,17), (15,13,9), (15,20,13), (16,9,55), (16,13,14), (17,14,55), (17,15,15), (18,1,11), (18,4,11), (18,8,11), (18,13,2), (18,15,11), (18,16,13), (18,23,10), (19,0,65), (19,13,2), (19,23,2), (20,0,69), (21,0,69), (22,19,55), (22,20,14), (23,4,15), (23,21,55)])
]
theorem allocationsA24B1Residual2_checked :
    allocationsA24B1Residual2.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B1Residual2_checked
end RectangularH3.EarlyTransport46
