import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B2Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (117, 1301, [(0,17,59), (1,18,59), (2,19,59), (3,6,59), (4,11,59), (5,9,59), (6,13,46), (6,20,13), (7,1,46), (7,2,14), (8,16,59), (9,20,59), (10,4,59), (11,2,59), (12,17,34), (12,18,25), (13,3,46), (13,4,13), (14,5,46), (14,9,14), (15,0,25), (15,19,34), (16,8,36), (16,15,23), (17,6,34), (17,7,15), (17,14,2), (17,20,8), (18,0,11), (18,4,7), (18,14,13), (18,15,13), (18,21,15), (19,1,12), (19,2,6), (19,3,2), (19,4,2), (19,5,2), (19,9,6), (19,10,2), (19,11,8), (19,12,2), (19,13,2), (19,16,6), (19,18,9), (20,10,46), (20,11,13), (21,12,46), (21,16,14)])
]
theorem allocationsA22B2Residual3_checked :
    allocationsA22B2Residual3.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B2Residual3_checked
end RectangularH3.EarlyTransport46
