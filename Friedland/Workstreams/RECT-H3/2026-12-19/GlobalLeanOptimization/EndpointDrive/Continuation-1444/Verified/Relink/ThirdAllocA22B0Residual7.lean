import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual7 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (105, 1169, [(0,17,53), (1,18,53), (2,19,53), (3,6,53), (4,11,53), (5,9,53), (6,13,40), (6,20,13), (7,1,40), (7,2,14), (8,16,53), (9,20,53), (10,4,53), (11,2,53), (12,17,28), (12,18,25), (13,3,40), (13,4,13), (14,5,40), (14,9,14), (15,0,25), (15,19,28), (16,8,30), (16,15,23), (17,6,28), (17,7,9), (17,14,9), (17,21,7), (18,0,26), (18,1,2), (18,3,2), (18,4,2), (18,5,2), (18,10,2), (18,11,2), (18,12,2), (18,13,2), (18,15,7), (18,20,2), (18,21,2), (19,0,50), (19,18,3), (20,10,40), (20,11,13), (21,12,40), (21,16,14)])
]
theorem allocationsA22B0Residual7_checked :
    allocationsA22B0Residual7.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual7_checked
end RectangularH3.EarlyTransport46
