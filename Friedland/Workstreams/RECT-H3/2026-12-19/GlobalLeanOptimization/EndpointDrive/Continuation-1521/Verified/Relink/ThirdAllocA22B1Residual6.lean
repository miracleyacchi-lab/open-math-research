import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (112, 1246, [(0,12,56), (1,3,57), (2,6,56), (3,0,49), (3,2,8), (4,9,57), (5,14,56), (6,5,49), (6,8,8), (7,17,57), (8,20,56), (9,11,49), (9,13,8), (10,1,57), (11,8,5), (11,19,51), (12,8,46), (12,15,11), (13,4,10), (13,18,23), (13,21,23), (14,16,49), (14,19,8), (15,7,23), (15,10,23), (15,20,11), (16,6,21), (16,12,21), (16,14,14), (17,2,41), (17,8,16), (18,1,20), (18,3,20), (18,9,17), (19,0,2), (19,4,13), (19,9,2), (19,14,7), (19,15,12), (19,17,20), (20,13,41), (20,19,16), (21,2,37), (21,5,2), (21,9,2), (21,11,2), (21,13,2), (21,16,2), (21,20,10)])
]
theorem allocationsA22B1Residual6_checked :
    allocationsA22B1Residual6.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual6_checked
end RectangularH3.EarlyTransport46
