import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (129, 1564, [(0,3,65), (1,13,65), (2,20,65), (3,16,65), (4,10,51), (4,16,14), (5,1,15), (5,22,51), (6,8,65), (7,15,65), (8,1,65), (9,4,65), (10,2,51), (10,3,14), (11,7,51), (11,8,15), (12,0,26), (12,18,39), (13,6,39), (13,12,26), (14,0,2), (14,5,16), (14,11,16), (14,17,16), (14,23,15), (15,0,11), (15,1,7), (15,3,9), (15,4,7), (15,12,13), (15,13,9), (15,20,9), (16,9,51), (16,13,14), (17,14,51), (17,15,15), (18,3,40), (18,8,7), (18,15,7), (18,16,9), (18,23,2), (19,13,65), (20,16,65), (21,20,65), (22,19,51), (22,20,14), (23,4,15), (23,21,51)])
]
theorem allocationsA24B0Residual6_checked :
    allocationsA24B0Residual6.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual6_checked
end RectangularH3.EarlyTransport46
