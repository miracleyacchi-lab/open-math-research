import ShortPaper679Trial1520
namespace RectangularH3.ShortPaper1520
open Packed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
theorem paper679_W400 : verifyRange (fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (400+j)) 18 = true := by rfl
end RectangularH3.ShortPaper1520
