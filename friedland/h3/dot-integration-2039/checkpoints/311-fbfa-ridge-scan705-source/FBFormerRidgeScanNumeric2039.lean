import FinitePostDPScanVNumeric2039

/-! SOURCE ONLY: original U2Convex29.twoTests and Screen705.scan705.
    Nat truncation, implication guards, strict inequalities, and 2*j
    scan extent are copied literally. No replacement by WideV24.cut. -/
namespace RectangularH3.DotFiniteCoverage2039.FormerRidgeNumeric
open WideV24Numeric

def twoTests (E c r w B : Nat) : Prop :=
  let q:=min E (r*w/c)
  let v:=vertex (E+c) B w q
  let z:=vertex E B (max w (q+1)) E
  (w≤q → (E+c)*v+B*w<1+r*w+v*v+B*v) ∧
  (q<E → E*z+B*w<z*z+B*z)

instance (E c r w B : Nat) : Decidable (twoTests E c r w B) := by
  unfold twoTests
  dsimp only
  infer_instance

def scan705 (l e c r j : Nat) : Bool :=
  (List.range (2*j)).all fun w=>decide (twoTests e c r w (charge705 l j w))
end RectangularH3.DotFiniteCoverage2039.FormerRidgeNumeric
