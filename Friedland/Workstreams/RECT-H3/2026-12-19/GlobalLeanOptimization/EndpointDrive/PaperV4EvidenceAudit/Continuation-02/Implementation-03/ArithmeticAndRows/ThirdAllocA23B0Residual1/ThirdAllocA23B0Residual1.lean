import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (83, 969, [(0,17,42), (1,18,42), (2,19,42), (3,20,42), (4,6,42), (5,11,32), (5,21,10), (6,14,29), (6,21,13), (7,1,29), (7,2,14), (8,4,32), (8,13,10), (9,2,30), (9,21,12), (10,9,30), (10,13,12), (11,0,18), (11,8,6), (11,16,18), (12,17,16), (12,18,16), (12,19,10), (13,6,16), (13,8,10), (13,20,16), (14,3,29), (14,4,13), (15,5,29), (15,9,14), (16,2,16), (16,8,2), (16,13,8), (16,19,6), (16,21,10), (17,0,42), (18,0,42), (19,0,42), (20,0,42), (21,10,29), (21,11,13), (22,12,29), (22,13,14)])
]
theorem allocationsA23B0Residual1_checked :
    allocationsA23B0Residual1.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual1_checked
end RectangularH3.EarlyTransport46
