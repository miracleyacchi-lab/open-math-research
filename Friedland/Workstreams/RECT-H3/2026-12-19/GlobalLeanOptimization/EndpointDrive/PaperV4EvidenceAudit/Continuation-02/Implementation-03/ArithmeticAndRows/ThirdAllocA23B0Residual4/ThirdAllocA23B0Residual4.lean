import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (86, 1003, [(0,7,43), (1,12,44), (2,17,43), (3,0,36), (3,2,8), (4,6,44), (5,11,43), (6,16,44), (7,13,43), (8,5,36), (8,7,8), (9,18,44), (10,21,43), (11,1,44), (12,3,43), (13,10,36), (13,12,8), (14,8,44), (15,2,41), (15,17,2), (16,7,14), (16,12,13), (16,19,9), (16,22,8), (17,3,7), (17,4,9), (17,9,9), (17,11,2), (17,14,9), (17,21,7), (18,15,36), (18,17,8), (19,1,6), (19,6,6), (19,8,6), (19,13,7), (19,16,5), (19,17,12), (19,18,2), (20,0,24), (20,5,2), (20,10,2), (20,11,5), (20,15,2), (20,16,2), (20,18,4), (20,22,2), (21,2,8), (21,20,36), (22,1,42), (22,20,2)])
]
theorem allocationsA23B0Residual4_checked :
    allocationsA23B0Residual4.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual4_checked
end RectangularH3.EarlyTransport46
