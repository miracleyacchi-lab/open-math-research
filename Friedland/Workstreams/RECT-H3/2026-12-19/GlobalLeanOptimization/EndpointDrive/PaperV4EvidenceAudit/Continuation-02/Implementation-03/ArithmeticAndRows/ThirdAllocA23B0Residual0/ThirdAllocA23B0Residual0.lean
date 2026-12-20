import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (82, 957, [(0,7,41), (1,12,42), (2,17,41), (3,0,34), (3,2,8), (4,6,42), (5,11,41), (6,16,42), (7,13,41), (8,5,34), (8,7,8), (9,18,42), (10,21,41), (11,1,42), (12,3,41), (13,10,34), (13,12,8), (14,8,42), (15,2,37), (15,17,4), (16,4,5), (16,7,12), (16,12,11), (16,19,7), (16,22,7), (17,1,4), (17,3,5), (17,6,3), (17,9,7), (17,11,5), (17,13,5), (17,14,7), (17,21,5), (18,15,34), (18,17,8), (19,0,12), (19,4,2), (19,5,2), (19,6,2), (19,8,4), (19,10,2), (19,15,2), (19,16,4), (19,17,8), (19,18,4), (20,5,41), (21,2,8), (21,20,34), (22,6,40), (22,20,2)])
]
theorem allocationsA23B0Residual0_checked :
    allocationsA23B0Residual0.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual0_checked
end RectangularH3.EarlyTransport46
