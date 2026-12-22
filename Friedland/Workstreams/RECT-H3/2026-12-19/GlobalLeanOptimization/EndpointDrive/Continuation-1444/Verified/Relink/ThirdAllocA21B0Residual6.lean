import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (73, 779, [(0,8,37), (1,12,37), (2,13,37), (3,14,37), (4,15,37), (5,16,37), (6,17,37), (7,18,37), (8,1,27), (8,5,10), (9,1,12), (9,19,25), (10,2,25), (10,3,13), (11,9,37), (12,3,25), (12,7,12), (13,15,14), (13,16,14), (13,17,9), (14,0,6), (14,5,17), (14,18,14), (15,8,14), (15,9,2), (15,11,16), (15,17,5), (16,12,14), (16,13,14), (16,14,9), (17,0,10), (17,7,13), (17,9,12), (17,19,2), (18,1,26), (18,2,2), (18,4,2), (18,6,2), (18,14,5), (19,4,25), (19,5,12), (20,6,25), (20,7,13)])
]
theorem allocationsA21B0Residual6_checked :
    allocationsA21B0Residual6.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual6_checked
end RectangularH3.EarlyTransport46
