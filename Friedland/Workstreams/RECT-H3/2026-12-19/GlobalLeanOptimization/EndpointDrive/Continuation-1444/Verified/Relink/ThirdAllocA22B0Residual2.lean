import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B0Residual2 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (100, 1114, [(0,12,50), (1,3,51), (2,6,50), (3,0,43), (3,2,8), (4,9,51), (5,14,50), (6,5,43), (6,8,8), (7,17,51), (8,20,50), (9,11,43), (9,13,8), (10,1,51), (11,8,11), (11,19,39), (12,8,28), (12,15,17), (12,18,6), (13,4,17), (13,7,16), (13,21,17), (14,16,43), (14,19,8), (15,6,15), (15,10,17), (15,12,4), (15,20,15), (16,1,14), (16,3,14), (16,9,7), (16,14,15), (17,2,35), (17,8,16), (18,0,7), (18,2,2), (18,5,2), (18,7,2), (18,9,7), (18,11,2), (18,12,11), (18,13,2), (18,16,2), (18,17,14), (19,2,39), (19,18,11), (20,13,35), (20,19,16), (21,5,51)])
]
theorem allocationsA22B0Residual2_checked :
    allocationsA22B0Residual2.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B0Residual2_checked
end RectangularH3.EarlyTransport46
