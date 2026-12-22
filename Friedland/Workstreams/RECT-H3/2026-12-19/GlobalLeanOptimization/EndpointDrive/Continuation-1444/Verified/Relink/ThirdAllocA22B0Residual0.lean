import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (98, 1092, [(0,12,49), (1,3,50), (2,6,49), (3,0,42), (3,2,8), (4,9,50), (5,14,49), (6,5,42), (6,8,8), (7,17,50), (8,20,49), (9,11,42), (9,13,8), (10,1,50), (11,8,12), (11,19,37), (12,8,25), (12,15,16), (12,18,9), (13,4,16), (13,7,15), (13,10,2), (13,21,16), (14,16,42), (14,19,8), (15,6,14), (15,10,14), (15,12,8), (15,20,14), (16,1,13), (16,3,13), (16,9,9), (16,14,14), (17,2,34), (17,8,16), (18,0,15), (18,2,2), (18,5,2), (18,7,2), (18,9,4), (18,11,2), (18,12,6), (18,13,2), (18,16,2), (18,17,13), (19,2,42), (19,18,7), (20,13,34), (20,19,16), (21,5,50)])
]
theorem allocationsA22B0Residual0_checked :
    allocationsA22B0Residual0.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual0_checked
end RectangularH3.EarlyTransport46
