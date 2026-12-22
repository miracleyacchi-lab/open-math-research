import ThirdNumericAllocationPilotNext

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

def allocationsA22B1Residual4 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (110, 1224, [(0,12,55), (1,3,56), (2,6,55), (3,0,48), (3,2,8), (4,9,56), (5,14,55), (6,5,48), (6,8,8), (7,17,56), (8,20,55), (9,11,48), (9,13,8), (10,1,56), (11,8,6), (11,19,49), (12,8,43), (12,15,13), (13,4,11), (13,18,22), (13,21,22), (14,16,48), (14,19,8), (15,7,22), (15,10,22), (15,20,12), (16,6,20), (16,12,20), (16,14,15), (17,2,40), (17,8,16), (18,1,19), (18,3,19), (18,9,18), (19,0,2), (19,2,2), (19,4,11), (19,5,2), (19,9,2), (19,11,3), (19,14,5), (19,15,9), (19,17,19), (20,13,40), (20,19,16), (21,1,44), (21,13,2), (21,16,2), (21,20,8)])
]
theorem allocationsA22B1Residual4_checked :
    allocationsA22B1Residual4.all (fun x => decide (allocReceiptNext 22 x.1 x.2.1 x.2.2)) = true := by decide +kernel

#print axioms allocationsA22B1Residual4_checked
end RectangularH3.EarlyTransport46
