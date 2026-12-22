import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (103, 1147, [(0,17,52), (1,18,52), (2,19,52), (3,6,52), (4,11,52), (5,20,52), (6,13,39), (6,20,13), (7,1,39), (7,2,14), (8,4,52), (9,2,2), (9,16,50), (10,2,2), (10,9,50), (11,2,47), (11,15,5), (12,0,29), (12,8,23), (13,3,39), (13,4,13), (14,5,39), (14,9,14), (15,17,27), (15,18,25), (16,6,25), (16,19,27), (17,7,8), (17,8,4), (17,14,8), (17,15,24), (17,21,8), (18,0,26), (18,1,2), (18,3,2), (18,4,2), (18,5,2), (18,6,2), (18,8,2), (18,9,2), (18,10,2), (18,11,2), (18,12,2), (18,13,2), (18,16,2), (18,20,2), (19,0,50), (19,18,2), (20,10,39), (20,11,13), (21,12,39), (21,16,14)])
]
theorem allocationsA22B0Residual5_checked :
    allocationsA22B0Residual5.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual5_checked
end RectangularH3.EarlyTransport46
