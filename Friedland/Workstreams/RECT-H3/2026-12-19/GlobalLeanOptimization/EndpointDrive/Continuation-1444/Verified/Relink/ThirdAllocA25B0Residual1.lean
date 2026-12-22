import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA25B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (100, 1266, [(0,12,50), (1,3,51), (2,6,50), (3,0,42), (3,2,9), (4,9,51), (5,14,50), (6,5,42), (6,8,9), (7,17,51), (8,20,50), (9,11,42), (9,13,9), (10,23,51), (11,2,48), (11,13,2), (12,1,24), (12,15,12), (12,18,12), (12,21,3), (13,4,12), (13,7,12), (13,10,12), (13,20,2), (13,24,12), (14,16,42), (14,19,9), (15,6,10), (15,12,10), (15,13,29), (15,14,2), (16,3,9), (16,9,9), (16,14,6), (16,20,8), (16,21,9), (16,23,9), (17,2,9), (17,22,42), (18,0,28), (18,2,2), (18,5,2), (18,8,2), (18,11,2), (18,14,2), (18,16,2), (18,17,9), (18,22,2), (19,0,50), (20,8,33), (20,13,18), (21,0,49), (21,19,2), (22,0,50), (23,1,18), (23,19,33), (24,1,51)])
]
theorem allocationsA25B0Residual1_checked :
    allocationsA25B0Residual1.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA25B0Residual1_checked
end RectangularH3.EarlyTransport46
