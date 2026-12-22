import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (106, 1180, [(0,12,53), (1,3,54), (2,6,53), (3,0,46), (3,2,8), (4,9,54), (5,14,53), (6,5,46), (6,8,8), (7,17,54), (8,20,53), (9,11,46), (9,13,8), (10,1,54), (11,8,8), (11,19,45), (12,8,37), (12,15,17), (13,4,13), (13,18,20), (13,21,20), (14,16,46), (14,19,8), (15,7,20), (15,10,20), (15,20,14), (16,6,18), (16,12,18), (16,14,17), (17,2,38), (17,8,16), (18,1,17), (18,3,17), (18,9,17), (18,17,3), (19,0,17), (19,2,2), (19,4,7), (19,5,2), (19,11,2), (19,13,2), (19,14,2), (19,15,3), (19,16,2), (19,17,14), (20,13,38), (20,19,16), (21,1,50), (21,20,4)])
]
theorem allocationsA22B1Residual0_checked :
    allocationsA22B1Residual0.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual0_checked
end RectangularH3.EarlyTransport46
