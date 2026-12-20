import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (85, 992, [(0,17,43), (1,18,43), (2,19,43), (3,20,43), (4,6,43), (5,11,34), (5,21,9), (6,14,30), (6,21,13), (7,1,30), (7,2,14), (8,4,34), (8,13,9), (9,2,32), (9,21,11), (10,9,32), (10,13,11), (11,0,19), (11,8,5), (11,16,19), (12,17,17), (12,18,17), (12,19,9), (13,6,17), (13,20,17), (13,21,9), (14,3,30), (14,4,13), (15,5,30), (15,9,14), (16,2,4), (16,8,14), (16,13,12), (16,19,8), (16,21,5), (17,0,43), (18,0,43), (19,0,43), (20,0,43), (21,10,30), (21,11,13), (22,12,30), (22,13,14)])
]
theorem allocationsA23B0Residual3_checked :
    allocationsA23B0Residual3.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual3_checked
end RectangularH3.EarlyTransport46
