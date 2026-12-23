import ShortPaper679Trial1520
namespace RectangularH3.ShortPaper1520
open Packed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
theorem paper679_Rows144 : verifyRange (fun j=>(fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) (144+j)) 64 = true := by rfl
theorem paper679_W144 : verifyRange (fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (144+j)) 64 = true := by rfl
theorem paper679_Q144 : verifyRange (fun j=>(fun u=>decide (goodWord 378 8191 (Q679.at u))) (144+j)) 64 = true := by rfl
end RectangularH3.ShortPaper1520
