import ShortPaper6811Data1550
namespace RectangularH3.ShortPaper1520
open Packed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
theorem paper6811_Rows400 : verifyRange (fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (400+j)) 48 = true := by rfl
theorem paper6811_Coeff400 : verifyRange (fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (400+j)) 48 = true := by rfl
theorem paper6811_W400 : verifyRange (fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (400+j)) 48 = true := by rfl
theorem paper6811_Q400 : verifyRange (fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (400+j)) 48 = true := by rfl
end RectangularH3.ShortPaper1520
