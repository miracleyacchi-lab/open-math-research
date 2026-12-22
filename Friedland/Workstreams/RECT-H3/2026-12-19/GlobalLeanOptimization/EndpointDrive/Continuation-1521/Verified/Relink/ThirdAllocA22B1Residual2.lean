import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (108, 1202, [(0,12,54), (1,3,55), (2,6,54), (3,0,47), (3,2,8), (4,9,55), (5,14,54), (6,5,47), (6,8,8), (7,17,55), (8,20,54), (9,11,47), (9,13,8), (10,1,55), (11,8,7), (11,19,47), (12,8,40), (12,15,15), (13,4,12), (13,18,21), (13,21,21), (14,16,47), (14,19,8), (15,7,21), (15,10,21), (15,20,13), (16,6,19), (16,12,19), (16,14,16), (17,2,39), (17,8,16), (18,1,18), (18,3,18), (18,9,17), (18,17,2), (19,0,8), (19,2,2), (19,4,9), (19,5,2), (19,9,2), (19,11,2), (19,13,2), (19,14,3), (19,15,6), (19,16,2), (19,17,16), (20,13,39), (20,19,16), (21,1,49), (21,20,6)])
]
theorem allocationsA22B1Residual2_checked :
    allocationsA22B1Residual2.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual2_checked
end RectangularH3.EarlyTransport46
