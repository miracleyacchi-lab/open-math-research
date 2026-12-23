import Partial62021Data1630
namespace RectangularH3.ShortPaper1630
open Packed5 RectangularH3.ShortPaper1520
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
theorem paper62021_Rows112 : verifyRange (fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (112+j)) 48 = true := by rfl
theorem paper62021_Coeff112 : verifyRange (fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (112+j)) 48 = true := by rfl
theorem paper62021_W112 : verifyRange (fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (112+j)) 48 = true := by rfl
theorem paper62021_Q112 : verifyRange (fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (112+j)) 48 = true := by rfl
end RectangularH3.ShortPaper1630
