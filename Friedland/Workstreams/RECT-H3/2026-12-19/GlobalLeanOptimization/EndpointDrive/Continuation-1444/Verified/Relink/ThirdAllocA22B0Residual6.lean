import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (104, 1158, [(0,12,52), (1,3,53), (2,6,52), (3,0,45), (3,2,8), (4,9,53), (5,14,52), (6,5,45), (6,8,8), (7,17,53), (8,20,52), (9,11,45), (9,13,8), (10,1,53), (11,8,9), (11,19,43), (12,8,34), (12,15,19), (13,4,14), (13,18,19), (13,21,19), (14,16,45), (14,19,8), (15,7,19), (15,10,19), (15,20,15), (16,1,2), (16,6,17), (16,12,17), (16,14,16), (17,2,37), (17,8,16), (18,1,5), (18,3,16), (18,9,16), (18,17,16), (19,0,26), (19,1,9), (19,2,2), (19,4,5), (19,5,2), (19,11,2), (19,13,2), (19,14,2), (19,16,2), (20,13,37), (20,19,16), (21,1,51), (21,20,2)])
]
theorem allocationsA22B0Residual6_checked :
    allocationsA22B0Residual6.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual6_checked
end RectangularH3.EarlyTransport46
