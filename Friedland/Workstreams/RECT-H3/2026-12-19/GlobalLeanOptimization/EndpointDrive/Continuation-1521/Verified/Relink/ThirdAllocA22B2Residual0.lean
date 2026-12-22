import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B2Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (114, 1268, [(0,12,57), (1,3,58), (2,6,57), (3,0,50), (3,2,8), (4,9,58), (5,14,57), (6,5,50), (6,8,8), (7,17,58), (8,20,57), (9,11,50), (9,13,8), (10,1,58), (11,8,4), (11,19,53), (12,8,49), (12,15,9), (13,18,24), (13,20,9), (13,21,24), (14,16,50), (14,19,8), (15,4,24), (15,7,13), (15,17,21), (16,6,22), (16,10,24), (16,12,11), (17,2,42), (17,8,16), (18,1,21), (18,3,2), (18,14,22), (18,20,13), (19,0,2), (19,3,19), (19,9,21), (19,15,15), (20,13,42), (20,19,16), (21,1,26), (21,2,2), (21,5,2), (21,7,11), (21,11,2), (21,12,11), (21,13,2), (21,16,2)])
]
theorem allocationsA22B2Residual0_checked :
    allocationsA22B2Residual0.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B2Residual0_checked
end RectangularH3.EarlyTransport46
