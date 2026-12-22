import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B2Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (120, 1334, [(0,19,60), (1,12,61), (2,6,60), (3,0,52), (3,2,9), (4,9,61), (5,14,60), (6,5,52), (6,8,9), (7,17,61), (8,1,60), (9,11,52), (9,13,9), (10,3,61), (11,2,7), (11,13,53), (12,2,32), (12,19,29), (13,15,27), (13,18,27), (13,21,6), (14,16,52), (14,19,9), (15,4,16), (15,17,24), (15,21,21), (16,1,6), (16,7,27), (16,10,27), (17,2,20), (17,20,41), (18,3,11), (18,6,25), (18,14,25), (19,0,3), (19,1,9), (19,9,24), (19,12,24), (20,8,43), (20,13,18), (21,1,12), (21,2,10), (21,3,13), (21,4,11), (21,5,3), (21,8,3), (21,11,3), (21,16,3), (21,20,3)])
]
theorem allocationsA22B2Residual6_checked :
    allocationsA22B2Residual6.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B2Residual6_checked
end RectangularH3.EarlyTransport46
