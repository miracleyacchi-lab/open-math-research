import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA25B0Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (103, 1303, [(0,14,52), (1,18,52), (2,19,52), (3,20,52), (4,21,52), (5,22,52), (6,11,48), (6,23,4), (7,15,38), (7,23,14), (8,1,38), (8,2,15), (9,7,52), (10,4,48), (10,13,4), (11,2,46), (11,6,6), (12,6,8), (12,23,44), (13,6,32), (13,17,20), (14,0,10), (14,13,42), (15,3,38), (15,4,14), (16,5,38), (16,6,15), (17,9,26), (17,19,24), (17,20,2), (18,7,4), (18,21,24), (18,22,24), (19,7,4), (19,14,24), (19,18,24), (20,0,24), (20,7,16), (20,8,2), (20,16,2), (20,17,6), (20,24,2), (21,0,30), (21,20,22), (22,0,52), (23,10,38), (23,11,14), (24,12,38), (24,13,15)])
]
theorem allocationsA25B0Residual4_checked :
    allocationsA25B0Residual4.all (fun x => decide (allocReceiptNext 25 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA25B0Residual4_checked
end RectangularH3.EarlyTransport46
