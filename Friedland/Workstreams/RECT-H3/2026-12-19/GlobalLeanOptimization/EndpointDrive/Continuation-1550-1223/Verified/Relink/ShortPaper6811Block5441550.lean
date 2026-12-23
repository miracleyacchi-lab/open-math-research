import ShortPaper6811Data1550
namespace RectangularH3.ShortPaper1520
open Packed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
theorem paper6811_W544 : verifyRange (fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (544+j)) 31 = true := by rfl
end RectangularH3.ShortPaper1520
