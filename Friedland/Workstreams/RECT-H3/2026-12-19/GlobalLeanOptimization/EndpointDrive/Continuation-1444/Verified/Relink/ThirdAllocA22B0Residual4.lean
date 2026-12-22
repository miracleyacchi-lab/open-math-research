import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (102, 1136, [(0,12,51), (1,3,52), (2,6,51), (3,0,44), (3,2,8), (4,9,52), (5,14,51), (6,5,44), (6,8,8), (7,17,52), (8,20,51), (9,11,44), (9,13,8), (10,1,52), (11,8,10), (11,19,41), (12,8,31), (12,15,18), (12,18,3), (13,4,18), (13,7,15), (13,21,18), (14,16,44), (14,19,8), (15,6,16), (15,10,18), (15,12,2), (15,20,16), (16,1,15), (16,3,5), (16,14,16), (16,18,15), (17,2,36), (17,8,16), (18,3,8), (18,9,15), (18,12,14), (18,17,15), (19,0,36), (19,2,2), (19,3,2), (19,5,2), (19,7,3), (19,11,2), (19,13,2), (19,16,2), (20,13,36), (20,19,16), (21,1,52)])
]
theorem allocationsA22B0Residual4_checked :
    allocationsA22B0Residual4.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual4_checked
end RectangularH3.EarlyTransport46
