import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA25B0Residual0 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (99, 1253, [(0,14,50), (1,18,50), (2,19,50), (3,20,50), (4,21,50), (5,22,50), (6,11,44), (6,23,6), (7,15,36), (7,23,14), (8,1,36), (8,2,15), (9,7,50), (10,4,44), (10,13,6), (11,2,42), (11,6,8), (12,6,12), (12,23,38), (13,0,24), (13,9,2), (13,17,24), (14,13,36), (14,18,14), (15,3,36), (15,4,14), (16,5,36), (16,6,15), (17,19,22), (17,20,22), (17,21,6), (18,6,22), (18,7,6), (18,22,22), (19,9,22), (19,14,22), (19,21,6), (20,2,26), (20,7,16), (20,18,8), (21,1,50), (22,0,40), (22,21,10), (23,10,36), (23,11,14), (24,12,36), (24,13,15)])
]
theorem allocationsA25B0Residual0_checked :
    allocationsA25B0Residual0.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA25B0Residual0_checked
end RectangularH3.EarlyTransport46
