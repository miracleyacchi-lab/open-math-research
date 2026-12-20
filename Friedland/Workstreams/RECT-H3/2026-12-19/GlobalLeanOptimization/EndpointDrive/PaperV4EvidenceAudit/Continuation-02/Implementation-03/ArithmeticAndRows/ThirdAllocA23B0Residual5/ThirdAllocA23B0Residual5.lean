import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA23B0Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (87, 1015, [(0,17,44), (1,18,44), (2,19,44), (3,20,44), (4,6,44), (5,11,36), (5,21,8), (6,14,31), (6,21,13), (7,1,31), (7,2,14), (8,4,36), (8,13,8), (9,2,34), (9,21,10), (10,9,34), (10,13,10), (11,0,20), (11,8,4), (11,16,20), (12,17,18), (12,18,18), (12,19,8), (13,6,8), (13,20,18), (13,21,18), (14,3,31), (14,4,13), (15,5,31), (15,9,14), (16,6,2), (16,8,16), (16,13,16), (16,19,10), (17,0,36), (17,6,8), (18,0,44), (19,0,44), (20,0,44), (21,10,31), (21,11,13), (22,12,31), (22,13,14)])
]
theorem allocationsA23B0Residual5_checked :
    allocationsA23B0Residual5.all (fun x => decide (allocReceiptNext 23 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA23B0Residual5_checked
end RectangularH3.EarlyTransport46
