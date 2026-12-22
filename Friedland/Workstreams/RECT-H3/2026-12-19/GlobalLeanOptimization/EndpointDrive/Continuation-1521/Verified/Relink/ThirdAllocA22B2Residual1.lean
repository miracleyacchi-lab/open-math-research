import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B2Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (115, 1279, [(0,17,58), (1,18,58), (2,19,58), (3,6,58), (4,11,58), (5,9,58), (6,13,45), (6,20,13), (7,1,45), (7,2,14), (8,16,58), (9,20,58), (10,4,58), (11,2,58), (12,17,33), (12,18,25), (13,3,45), (13,4,13), (14,5,45), (14,9,14), (15,0,25), (15,19,33), (16,8,35), (16,15,23), (17,6,33), (17,7,14), (17,14,11), (18,0,10), (18,2,2), (18,4,7), (18,11,6), (18,15,12), (18,20,7), (18,21,14), (19,1,22), (19,2,3), (19,3,2), (19,5,2), (19,9,5), (19,10,2), (19,11,2), (19,12,2), (19,13,2), (19,14,3), (19,16,5), (19,18,8), (20,10,45), (20,11,13), (21,12,45), (21,16,14)])
]
theorem allocationsA22B2Residual1_checked :
    allocationsA22B2Residual1.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B2Residual1_checked
end RectangularH3.EarlyTransport46
