import SharedSpineNativeNormalReverse
import SharedSpineSchubertRawPairPivot

namespace RectangularH3.LowDeficit
open Matrix Module LinearMap MvPolynomial
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- The raw GS with all pair dimensions, packaged without elaborating
the entire existential telescope at each chained consumer. -/
structure HigherActualRawGS1732
    {Z : Type} {a b r k E f : ℕ} (pa : Fin a) (pb : Fin b)
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ) where
  mkLabel : Fin k ↪ Fin r
  dualCoord : Matrix (Fin E) (Fin a × Fin b) ℂ
  er : Fin k → Fin (r+(a-1)+(b-1)) ⊕ Fin 2 ≃ MarkPairArm a b r
  ec : Fin k → Fin (r+(a-1)+(b-1)) ⊕ Fin f ≃ Fin a × Fin b
  GS : MvPolynomial Z ℂ
  nonzero : GS ≠ 0
  read :
    let p := r+(a-1)+(b-1)
    let X v (i : Fin r) (j : Fin a) := v (vars (.inl (i,j)))
    let Y v (i : Fin r) (j : Fin b) := v (vars (.inr (i,j)))
    ∀ v : Z → ℂ, eval v GS ≠ 0 →
          (∀ i, X v i pa ≠ 0 ∧ Y v i pb ≠ 0) ∧
          finrank ℂ (radialSpan (X v) (Y v)) = r ∧
          (∀ i, finrank ℂ (LinearMap.range
            ((((radialSpan (X v) (Y v)).mkQ).comp (pairDLinear (X v i) (Y v i))).comp
              (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1)) ∧
          ∃ A : Fin k → Matrix (Fin p ⊕ Fin f) (Fin f) ℂ,
          (∀ i, LinearMap.range (A i).mulVecLin =
            LinearMap.ker ((rawPairNormalConstraint (X v) (Y v) (mkLabel i)).submatrix
              (er i) (ec i)).mulVecLin) ∧
          eval (fun t => (dualCoord.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0

#print axioms HigherActualRawGS1732
end RectangularH3.LowDeficit
