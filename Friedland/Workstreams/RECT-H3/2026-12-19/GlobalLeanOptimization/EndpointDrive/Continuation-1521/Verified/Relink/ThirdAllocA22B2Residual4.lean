import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B2Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (118, 1312, [(0,12,59), (1,3,60), (2,6,59), (3,0,52), (3,2,8), (4,9,60), (5,14,59), (6,5,52), (6,8,8), (7,17,60), (8,20,59), (9,11,52), (9,13,8), (10,1,60), (11,8,2), (11,19,57), (12,8,55), (12,15,5), (13,18,26), (13,20,7), (13,21,26), (14,16,52), (14,19,8), (15,4,26), (15,7,11), (15,17,23), (16,6,16), (16,10,26), (16,20,17), (17,2,44), (17,8,16), (18,1,12), (18,12,24), (18,14,24), (19,0,2), (19,3,23), (19,9,23), (19,15,11), (20,13,44), (20,19,16), (21,1,11), (21,2,8), (21,5,2), (21,6,8), (21,7,15), (21,11,2), (21,13,2), (21,15,10), (21,16,2)])
]
theorem allocationsA22B2Residual4_checked :
    allocationsA22B2Residual4.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B2Residual4_checked
end RectangularH3.EarlyTransport46
