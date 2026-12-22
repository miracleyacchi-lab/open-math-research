import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA25B0Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (102, 1291, [(0,12,51), (1,3,52), (2,6,51), (3,0,43), (3,2,9), (4,9,52), (5,14,51), (6,5,43), (6,8,9), (7,17,52), (8,20,51), (9,11,43), (9,13,9), (10,23,52), (11,2,51), (12,1,26), (12,15,13), (12,18,13), (13,4,13), (13,7,12), (13,21,13), (13,24,13), (14,16,43), (14,19,9), (15,10,13), (15,13,33), (15,20,6), (16,3,8), (16,6,11), (16,12,11), (16,14,11), (16,23,10), (17,2,9), (17,22,43), (18,0,13), (18,3,2), (18,5,2), (18,7,2), (18,8,2), (18,9,10), (18,11,2), (18,16,2), (18,17,10), (18,20,5), (18,22,2), (19,0,51), (20,8,34), (20,13,18), (21,0,50), (21,19,2), (22,0,51), (23,1,18), (23,19,34), (24,1,52)])
]
theorem allocationsA25B0Residual3_checked :
    allocationsA25B0Residual3.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA25B0Residual3_checked
end RectangularH3.EarlyTransport46
