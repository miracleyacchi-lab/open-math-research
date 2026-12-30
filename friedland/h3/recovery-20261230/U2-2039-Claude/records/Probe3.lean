import TriAAP3
import Rim42
import CanonicalS1TrueFourAxisPositiveTailAndFullPaper679Dec26Part3
import ActualHardThreePhysical
import PivotAAList
open RectangularH3 RectangularH3.Gale RectangularH3.Backwards107
namespace RectangularH3.SmallW.Raw.ClaudeP3
open Layout ApplyZ MediumAA U2Sector40 StarP3

def ratioHit (b d E r u:ℕ) : Bool :=
  decide (E≤2*b ∧ E%d≤2*(E/d)) &&
    (List.range (b+1)).any (fun p =>
      let q:=(d*p+E-1)/E
      decide (0<q ∧ d*p≤q*E ∧ q*r≤p*(r-u)))

def paid (b d:ℕ) : Bool :=
  let E:=b+3+d
  let r:=5*b-E
  let u:=r*(b+3)/E
  decide (E%5=0 ∨ E%b=0 ∨
    (b%2=0 ∧ ((ShortPencil.Wide.slots 5 b r=5 ∧ 2*(5*u)≤2*r+5*(u+3)) ∨
              (ShortPencil.Wide.slots 5 b r=4 ∧ 2*(5*u)≤2*r+4*(u+3)) ∨
              (ShortPencil.Wide.slots 5 b r=3 ∧ 2*(5*u)≤2*r+3*(u+3)))) ∨
    (E%d=1 ∧ d+2≤b ∧ E/d-1+d+1≤b ∧ E+d-1≤r)) ||
  ratioHit b d E r u

#eval (pending.length, afterPrior.length, (pending.filter (fun z => !(paid z.1 z.2))).length,
  (afterPrior.filter (fun z => !(paid z.1 z.2))).length)
#eval (afterPrior.filter (fun z => !(paid z.1 z.2)))
#eval (RectangularH3.SmallW.Raw.Pivot.left16.filter (fun z => !(paid z.1 z.2)))
end RectangularH3.SmallW.Raw.ClaudeP3
