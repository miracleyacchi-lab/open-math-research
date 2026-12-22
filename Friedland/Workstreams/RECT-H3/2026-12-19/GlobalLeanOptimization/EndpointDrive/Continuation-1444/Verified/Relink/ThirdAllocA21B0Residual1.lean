import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA21B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (68, 727, [(0,13,34), (1,18,35), (2,6,34), (3,0,28), (3,2,7), (4,14,35), (5,8,34), (6,11,35), (7,16,34), (8,5,28), (8,7,7), (9,19,35), (10,1,34), (11,10,28), (11,13,7), (12,3,35), (13,4,3), (13,7,14), (13,9,2), (13,12,2), (13,17,3), (13,18,7), (13,20,3), (14,1,2), (14,4,15), (14,6,2), (14,8,2), (14,9,2), (14,12,2), (14,13,8), (14,16,2), (15,9,34), (16,15,28), (16,18,7), (17,12,35), (18,17,34), (19,2,21), (19,7,14), (20,1,35)])
]
theorem allocationsA21B0Residual1_checked :
    allocationsA21B0Residual1.all (fun x => decide (allocReceiptNext 21 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA21B0Residual1_checked
end RectangularH3.EarlyTransport46
