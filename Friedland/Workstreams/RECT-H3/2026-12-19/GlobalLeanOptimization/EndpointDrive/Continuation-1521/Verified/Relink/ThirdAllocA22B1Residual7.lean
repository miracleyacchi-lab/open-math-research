import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual7 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (113, 1257, [(0,17,57), (1,18,57), (2,19,57), (3,6,57), (4,11,57), (5,9,57), (6,13,44), (6,20,13), (7,1,44), (7,2,14), (8,16,57), (9,20,57), (10,4,57), (11,2,57), (12,17,32), (12,18,25), (13,3,44), (13,4,13), (14,5,44), (14,9,14), (15,0,25), (15,19,32), (16,8,34), (16,15,23), (17,6,32), (17,7,13), (17,14,12), (18,0,9), (18,2,4), (18,4,6), (18,9,2), (18,11,6), (18,15,11), (18,20,6), (18,21,13), (19,1,32), (19,3,2), (19,5,2), (19,9,2), (19,10,2), (19,12,2), (19,13,2), (19,14,2), (19,16,4), (19,18,7), (20,10,44), (20,11,13), (21,12,44), (21,16,14)])
]
theorem allocationsA22B1Residual7_checked :
    allocationsA22B1Residual7.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual7_checked
end RectangularH3.EarlyTransport46
