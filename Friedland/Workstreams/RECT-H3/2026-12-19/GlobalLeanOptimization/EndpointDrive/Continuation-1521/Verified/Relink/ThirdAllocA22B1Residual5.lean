import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (111, 1235, [(0,17,56), (1,18,56), (2,19,56), (3,6,56), (4,11,56), (5,9,56), (6,13,43), (6,20,13), (7,1,43), (7,2,14), (8,16,56), (9,20,56), (10,4,56), (11,2,56), (12,17,31), (12,18,25), (13,3,43), (13,4,13), (14,5,43), (14,9,14), (15,0,25), (15,19,31), (16,8,33), (16,15,23), (17,6,31), (17,7,12), (17,14,11), (17,21,2), (18,0,8), (18,1,2), (18,2,3), (18,3,2), (18,4,5), (18,9,3), (18,11,5), (18,15,10), (18,16,3), (18,20,5), (18,21,10), (19,1,40), (19,5,2), (19,10,2), (19,12,2), (19,13,2), (19,14,2), (19,18,6), (20,10,43), (20,11,13), (21,12,43), (21,16,14)])
]
theorem allocationsA22B1Residual5_checked :
    allocationsA22B1Residual5.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual5_checked
end RectangularH3.EarlyTransport46
