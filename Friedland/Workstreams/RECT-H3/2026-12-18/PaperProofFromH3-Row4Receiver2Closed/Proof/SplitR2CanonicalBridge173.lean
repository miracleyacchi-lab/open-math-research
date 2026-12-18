import SplitR2ChartReadback173
import SplitR2MiddleAlign173

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169 RectangularH3.SmallWide.Split173

theorem r2CanonicalS_fixed (D : R2FrozenReceiverFrame) (j : Fin 12) :
    r2CanonicalS (r2Frames D) j=r2FixedS D j := by
  fin_cases j <;> rfl

theorem r2CanonicalE_fixed (E0 : D0) (E14 : RectangularH3.SmallWide.Split167.D14) (j : Fin 12) :
    r2CanonicalE E0 E14 j=r2FixedE E0 E14 j := by
  fin_cases j <;> rfl

theorem r2CanonicalS_disj (D : R2FrozenReceiverFrame) (j : Fin 12)
    (u : Fin (66-(r2EmbeddingData j).s)) (v : Fin 27) :
    outPart (r2CanonicalS (r2Frames D) j) u ≠ outPart D v := by
  rw [r2CanonicalS_fixed]
  exact r2_fixed_disj D j u v

theorem r2_actual_nested_col (W : R2Data) (s : Fin 12) (j : Fin 27) :
    vecMul (r2NestedLiteralMid W.E0 W.E14 (r2Frames W.D) W.x s j)
      (Hc (r2Frames W.D) W.x 2) =
      ((r2NestedLiteral s (r2FixedS W.D s) W.D (r2FixedE W.E0 W.E14 s)).map (eval W.x)).col j := by
  rw [← r2CanonicalS_fixed,← r2CanonicalE_fixed,r2_Hc_two]
  exact r2_nested_middle_projected W.E0 W.E14 (r2Frames W.D) W.x W.D s j

#print axioms r2_actual_nested_col
end RectangularH3.SmallWide.Split171
