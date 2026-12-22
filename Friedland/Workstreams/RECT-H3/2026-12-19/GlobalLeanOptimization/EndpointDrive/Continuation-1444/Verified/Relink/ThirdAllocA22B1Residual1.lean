import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual1 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (107, 1191, [(0,17,54), (1,18,54), (2,19,54), (3,6,54), (4,11,54), (5,9,54), (6,13,41), (6,20,13), (7,1,41), (7,2,14), (8,16,54), (9,20,54), (10,4,54), (11,2,54), (12,17,29), (12,18,25), (13,3,41), (13,4,13), (14,5,41), (14,9,14), (15,0,25), (15,19,29), (16,8,31), (16,15,23), (17,6,29), (17,7,10), (17,14,10), (17,21,5), (18,0,14), (18,1,2), (18,2,2), (18,3,2), (18,4,3), (18,5,2), (18,9,2), (18,10,2), (18,11,3), (18,12,2), (18,13,2), (18,15,8), (18,16,2), (18,20,3), (18,21,5), (19,1,50), (19,18,4), (20,10,41), (20,11,13), (21,12,41), (21,16,14)])
]
theorem allocationsA22B1Residual1_checked :
    allocationsA22B1Residual1.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual1_checked
end RectangularH3.EarlyTransport46
