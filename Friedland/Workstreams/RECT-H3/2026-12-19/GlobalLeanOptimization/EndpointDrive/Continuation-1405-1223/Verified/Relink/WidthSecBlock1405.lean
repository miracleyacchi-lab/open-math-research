import WidthEdgeLabels1405
import Mathlib.Data.Matrix.Block
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
variable {E A B C : Type*} [DecidableEq E] [DecidableEq A]
/-- Literal polynomial low-row coefficient of the physical first-order
secured-edge change. Only the two old strip columns of this secured
edge contribute. The foreign-centre velocities are unchanged. -/
noncomputable def secDerivative1405 (f g : E→A) (s : A→ℂ) (i l : A) (sec : E) :
    Matrix (RowIndex B C) (ActiveRowCol1338 (edgeInc1405 f g) i)
      (MvPolynomial (WidthRaw E A B C) ℂ)
  | .inl b,.inl e =>
      if e.val=sec then MvPolynomial.C ((s (otherEnd1405 f g i e.val)-s l)/
          (s (otherEnd1405 f g i e.val)-s i))*X (.inl (e.val,b)) else 0
  | .inr (.inl c),.inr (.inl e) =>
      if e.val=sec then MvPolynomial.C ((s (otherEnd1405 f g i e.val)-s l)/
          (s (otherEnd1405 f g i e.val)-s i))*X (.inr (.inl (e.val,c))) else 0
  | _,_=>0

noncomputable def secPairBlock1405 (f g : E→A) (s : A→ℂ) (i l : A) (sec : E) :
    Matrix (RowIndex B C⊕RowIndex B C)
      (ActiveRowCol1338 (edgeInc1405 f g) i⊕ActiveRowCol1338 (edgeInc1405 f g) l)
      (MvPolynomial (WidthRaw E A B C) ℂ) :=
    Matrix.fromBlocks (activeRowMatrix1338 (edgeInc1405 f g) s i) 0
      (secDerivative1405 f g s i l sec) (activeRowMatrix1338 (edgeInc1405 f g) s l)

/-- Evaluating the polynomial pair block is literally the original
two reduced row matrices and the actual secured first-order block. -/
theorem sec_pair_block_eval1405 (f g : E→A) (s : A→ℂ) (i l : A) (sec : E)
    (v : WidthRaw E A B C→ℂ) :
    (secPairBlock1405 f g s i l sec).map (eval v)=
      Matrix.fromBlocks ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v)) 0
        ((secDerivative1405 f g s i l sec).map (eval v))
        ((activeRowMatrix1338 (edgeInc1405 f g) s l).map (eval v)) := by
  ext (a|a) (j|j) <;> simp [secPairBlock1405,Matrix.fromBlocks,Matrix.map_apply]
#print axioms sec_pair_block_eval1405
end RectangularH3.WidthStep
