import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (84, 980, [(0,7,42), (1,12,43), (2,17,42), (3,0,35), (3,2,8), (4,6,43), (5,11,42), (6,16,43), (7,13,42), (8,5,35), (8,7,8), (9,18,43), (10,21,42), (11,1,43), (12,3,42), (13,10,35), (13,12,8), (14,8,43), (15,2,39), (15,17,3), (16,4,2), (16,7,13), (16,12,12), (16,19,8), (16,22,8), (17,3,6), (17,4,6), (17,9,8), (17,11,6), (17,13,2), (17,14,8), (17,21,6), (18,15,35), (18,17,8), (19,0,2), (19,1,5), (19,5,2), (19,6,5), (19,8,5), (19,13,4), (19,16,5), (19,17,10), (19,18,5), (20,0,38), (20,10,2), (20,15,2), (21,2,8), (21,20,35), (22,1,41), (22,20,2)])
]
theorem allocationsA23B0Residual2_checked :
    allocationsA23B0Residual2.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual2_checked
end RectangularH3.EarlyTransport46
