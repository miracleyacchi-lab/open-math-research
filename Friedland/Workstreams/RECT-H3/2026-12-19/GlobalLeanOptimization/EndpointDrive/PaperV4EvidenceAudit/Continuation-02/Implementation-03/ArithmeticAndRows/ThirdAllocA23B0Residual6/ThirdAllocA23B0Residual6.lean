import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (88, 1026, [(0,7,44), (1,12,45), (2,17,44), (3,0,37), (3,2,8), (4,6,45), (5,11,44), (6,16,45), (7,13,44), (8,5,37), (8,7,8), (9,18,45), (10,21,44), (11,1,45), (12,3,44), (13,10,37), (13,12,8), (14,8,45), (15,2,42), (15,17,2), (16,7,15), (16,12,14), (16,19,10), (16,22,6), (17,3,6), (17,4,10), (17,9,10), (17,14,10), (17,21,8), (18,15,37), (18,17,8), (19,1,7), (19,6,7), (19,8,2), (19,11,8), (19,13,8), (19,17,13), (20,0,11), (20,2,2), (20,3,2), (20,5,2), (20,8,5), (20,10,2), (20,15,2), (20,16,7), (20,18,7), (20,22,4), (21,2,8), (21,20,37), (22,5,43), (22,20,2)])
]
theorem allocationsA23B0Residual6_checked :
    allocationsA23B0Residual6.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual6_checked
end RectangularH3.EarlyTransport46
