import ShortPaper679Decoded1520
namespace RectangularH3.ShortPaper1520
open Packed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

/-- Direct exact paper base: the first 16 rows, not a numerical seed search. -/
theorem trialRows679 : verifyRange
    (fun u => if h : u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false)
    16 = true := by rfl

theorem trialW679 : verifyRange (fun p=>decide (goodWord 378 127 (W679.at p))) 16=true := by rfl

theorem trialQ679 : verifyRange (fun p=>decide (goodWord 378 8191 (Q679.at p))) 16=true := by rfl

#print axioms trialRows679
#print axioms trialW679
#print axioms trialQ679
end RectangularH3.ShortPaper1520
