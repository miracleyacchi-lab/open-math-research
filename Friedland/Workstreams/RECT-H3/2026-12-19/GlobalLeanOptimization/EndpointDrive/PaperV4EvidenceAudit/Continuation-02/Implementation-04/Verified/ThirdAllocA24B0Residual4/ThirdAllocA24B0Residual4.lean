import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA24B0Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (125, 1516, [(0,3,63), (1,13,63), (2,20,63), (3,16,63), (4,10,49), (4,16,14), (5,1,15), (5,22,49), (6,8,63), (7,15,63), (8,1,63), (9,4,63), (10,2,49), (10,3,14), (11,7,49), (11,8,15), (12,0,26), (12,18,37), (13,6,37), (13,12,26), (14,0,7), (14,5,14), (14,11,14), (14,17,14), (14,23,14), (15,0,16), (15,1,5), (15,3,7), (15,4,5), (15,8,5), (15,12,11), (15,13,7), (15,20,7), (16,9,49), (16,13,14), (17,14,49), (17,15,15), (18,0,51), (18,15,5), (18,16,7), (19,0,63), (20,0,63), (21,0,63), (22,19,49), (22,20,14), (23,4,15), (23,21,49)])
]
theorem allocationsA24B0Residual4_checked :
    allocationsA24B0Residual4.all (fun x => decide (allocReceiptNext 24 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA24B0Residual4_checked
end RectangularH3.EarlyTransport46
