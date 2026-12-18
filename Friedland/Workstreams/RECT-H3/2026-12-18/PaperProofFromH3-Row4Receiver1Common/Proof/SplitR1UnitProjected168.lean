import SplitR1Data168
import SplitR1UnitOrigin168

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
noncomputable section

theorem r1_unit_projected_origin (W : R1Data) (s : Fin 28) (j : Fin 26) :
    let mid := midRaw W.x (label1 s j)
    let third := W.z (unit1Third s j)
    let F := (polyHead (b:=66) W.R (markRows own1)).map (eval W.x)
    box (axis 1) mid third ∈ sameRaw roster next address (midRaw W.x) W.z ∧
    pair (vecMul mid F) (vecMul third W.G) =
      pair (((receiver1Middle W.R W.S W.S' W.E W.E' (.inr s)).map (eval W.x)).col j)
        (axis (r1Slots s)) := by
  refine ⟨receiver1_unit_origin (frames1 W.R W.S W.S') W.x W.z W.heads W.pivots s j,?_⟩
  exact congrArg₂ pair (unitPoly_col r1block W.R s W.x j).symm
    (r1_unit_third_factor_of_full W.z W.G W.thirdAt s j)

#print axioms r1_unit_projected_origin
end
end RectangularH3.SmallWide.Split168
