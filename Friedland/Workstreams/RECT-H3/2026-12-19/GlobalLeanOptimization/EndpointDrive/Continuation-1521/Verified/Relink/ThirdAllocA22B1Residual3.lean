import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (109, 1213, [(0,17,55), (1,18,55), (2,19,55), (3,6,55), (4,11,55), (5,9,55), (6,13,42), (6,20,13), (7,1,42), (7,2,14), (8,16,55), (9,20,55), (10,4,55), (11,2,55), (12,17,30), (12,18,25), (13,3,42), (13,4,13), (14,5,42), (14,9,14), (15,0,25), (15,19,30), (16,8,32), (16,15,23), (17,6,30), (17,7,11), (17,14,11), (17,21,3), (18,0,7), (18,1,2), (18,2,2), (18,3,2), (18,4,4), (18,5,2), (18,9,2), (18,10,2), (18,11,4), (18,12,2), (18,13,3), (18,15,9), (18,16,2), (18,20,4), (18,21,8), (19,0,50), (19,18,5), (20,10,42), (20,11,13), (21,12,42), (21,16,14)])
]
theorem allocationsA22B1Residual3_checked :
    allocationsA22B1Residual3.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual3_checked
end RectangularH3.EarlyTransport46
