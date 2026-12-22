import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B2Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (119, 1323, [(0,17,60), (1,18,60), (2,19,60), (3,6,60), (4,11,60), (5,9,60), (6,13,47), (6,20,13), (7,1,47), (7,2,14), (8,16,60), (9,20,60), (10,4,60), (11,2,60), (12,17,35), (12,18,25), (13,3,47), (13,4,13), (14,5,47), (14,9,14), (15,0,25), (15,19,35), (16,8,37), (16,15,23), (17,6,35), (17,7,16), (17,20,9), (18,0,12), (18,4,2), (18,14,16), (18,15,14), (18,21,16), (19,1,2), (19,2,7), (19,3,2), (19,4,7), (19,5,2), (19,9,7), (19,10,2), (19,11,9), (19,12,2), (19,13,3), (19,16,7), (19,18,10), (20,10,47), (20,11,13), (21,12,47), (21,16,14)])
]
theorem allocationsA22B2Residual5_checked :
    allocationsA22B2Residual5.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B2Residual5_checked
end RectangularH3.EarlyTransport46
