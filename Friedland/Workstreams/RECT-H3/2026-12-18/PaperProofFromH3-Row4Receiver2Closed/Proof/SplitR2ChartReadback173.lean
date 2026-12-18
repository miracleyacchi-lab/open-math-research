import SplitR2Data173
import SplitFrozenNestedPolynomial172

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split169 RectangularH3.SmallWide.Split172

/-- This is literal evaluation of the same polynomial matrix on the same raw points;
it is not a comparison between independently specialized quotient charts. -/
theorem r2_Hc_eval (D : R2FrozenReceiverFrame) (x : Params → ℂ) (g : Fin 15) :
    Hc (r2Frames D) x g =
      literalHeadQuotient (r2Frames D g) (labels (midRaw x) (lab roster g)) := by
  unfold Hc Hp
  rw [eval_polyHead]
  congr 1
  exact evalMarkRows (lab roster g) (midRaw x)

theorem r2_Hc_zero (D : R2FrozenReceiverFrame) (x : Params → ℂ) :
    Hc (r2Frames D) x 0 = literalHeadQuotient (r2S0 D) (labels (midRaw x) (lab roster 0)) := by
  rw [r2_Hc_eval,r2_frames_zero]

theorem r2_Hc_one (D : R2FrozenReceiverFrame) (x : Params → ℂ) :
    Hc (r2Frames D) x 1 = literalHeadQuotient (r2S1 D) (labels (midRaw x) (lab roster 1)) := by
  rw [r2_Hc_eval,r2_frames_one]

theorem r2_Hc_two (D : R2FrozenReceiverFrame) (x : Params → ℂ) :
    Hc (r2Frames D) x 2 = literalHeadQuotient D (labels (midRaw x) (lab roster 2)) := by
  rw [r2_Hc_eval,r2_frames_two]

theorem r2_unit_chart_third (W : R2Data) (s j : Fin 27) :
    vecMul (W.z (unit2Third s j)) W.G=axis (r2UnitSlots s) :=
  r2_unit_third_of_full W.z W.G W.thirdAt s j

theorem r2_nested_chart_third (W : R2Data) (s : Fin 12) (j : Fin 27) :
    vecMul (W.z (r2NestedThird s j)) W.G=axis (r2NestedSlots s) :=
  r2_nested_third_of_full W.z W.G W.thirdAt s j

#print axioms r2_Hc_eval
#print axioms r2_nested_chart_third
end RectangularH3.SmallWide.Split171
