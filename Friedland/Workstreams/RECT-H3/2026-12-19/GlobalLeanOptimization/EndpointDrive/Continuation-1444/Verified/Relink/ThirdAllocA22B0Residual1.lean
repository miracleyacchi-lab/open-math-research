import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (99, 1103, [(0,17,50), (1,18,50), (2,19,50), (3,6,50), (4,11,48), (4,20,2), (5,4,48), (5,9,2), (6,13,37), (6,20,13), (7,1,37), (7,2,14), (8,16,47), (8,20,3), (9,2,47), (9,20,3), (10,9,45), (10,20,5), (11,15,14), (11,20,36), (12,0,27), (12,8,23), (13,3,37), (13,4,13), (14,5,37), (14,9,14), (15,17,25), (15,18,25), (16,6,25), (16,19,25), (17,1,2), (17,3,2), (17,4,2), (17,5,2), (17,7,6), (17,8,4), (17,10,2), (17,11,2), (17,12,3), (17,14,6), (17,15,13), (17,21,6), (18,0,48), (18,13,2), (19,0,50), (20,10,37), (20,11,13), (21,12,37), (21,16,14)])
]
theorem allocationsA22B0Residual1_checked :
    allocationsA22B0Residual1.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual1_checked
end RectangularH3.EarlyTransport46
