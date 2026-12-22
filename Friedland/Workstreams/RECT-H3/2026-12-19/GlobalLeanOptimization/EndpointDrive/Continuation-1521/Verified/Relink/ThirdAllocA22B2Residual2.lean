import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B2Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (116, 1290, [(0,12,58), (1,3,59), (2,6,58), (3,0,51), (3,2,8), (4,9,59), (5,14,58), (6,5,51), (6,8,8), (7,17,59), (8,20,58), (9,11,51), (9,13,8), (10,1,59), (11,8,3), (11,19,55), (12,8,52), (12,15,7), (13,18,25), (13,20,8), (13,21,25), (14,16,51), (14,19,8), (15,4,25), (15,7,12), (15,17,22), (16,6,23), (16,10,25), (16,12,10), (17,2,43), (17,8,16), (18,1,21), (18,14,23), (18,20,15), (19,0,2), (19,3,22), (19,9,22), (19,15,12), (20,13,43), (20,19,16), (21,1,2), (21,2,17), (21,5,2), (21,7,13), (21,11,2), (21,12,13), (21,13,2), (21,15,6), (21,16,2)])
]
theorem allocationsA22B2Residual2_checked :
    allocationsA22B2Residual2.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B2Residual2_checked
end RectangularH3.EarlyTransport46
