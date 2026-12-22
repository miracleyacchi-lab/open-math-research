import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual3 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (101, 1125, [(0,17,51), (1,18,51), (2,19,51), (3,6,51), (4,11,51), (5,20,51), (6,13,38), (6,20,13), (7,1,38), (7,2,14), (8,4,51), (9,2,2), (9,16,49), (10,2,2), (10,9,49), (11,2,45), (11,15,6), (12,0,28), (12,8,23), (13,3,38), (13,4,13), (14,5,38), (14,9,14), (15,17,26), (15,18,25), (16,6,25), (16,19,26), (17,1,3), (17,7,7), (17,8,5), (17,14,7), (17,15,22), (17,21,7), (18,1,39), (18,3,2), (18,5,2), (18,6,2), (18,10,2), (18,12,2), (18,13,2), (19,0,49), (19,18,2), (20,10,38), (20,11,13), (21,12,38), (21,16,14)])
]
theorem allocationsA22B0Residual3_checked :
    allocationsA22B0Residual3.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual3_checked
end RectangularH3.EarlyTransport46
