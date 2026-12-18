import ElevenSubmersionOpen
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

namespace RectangularH3.ElevenCore

/-- Finite sums of products of strictly differentiable scalar functions
have the derivative given by the coordinate product rule. -/
theorem strict_sum_products
    {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J]
    (a b : J → U → ℂ) (A B : J → U →L[ℂ] ℂ) (x : U)
    (ha : ∀ j, HasStrictFDerivAt (a j) (A j) x)
    (hb : ∀ j, HasStrictFDerivAt (b j) (B j) x) :
    HasStrictFDerivAt (fun y => ∑ j, a j y * b j y)
      (∑ j, a j x • B j + b j x • A j) x := by
  classical
  apply HasStrictFDerivAt.sum
  intro j _
  exact (ha j).mul (hb j)

/-- The cubic coordinate monomials in the incidence map. -/
theorem strict_triple_product
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (a b c : U → ℂ) (A B C : U →L[ℂ] ℂ) (x : U)
    (ha : HasStrictFDerivAt a A x)
    (hb : HasStrictFDerivAt b B x)
    (hc : HasStrictFDerivAt c C x) :
    HasStrictFDerivAt (fun y => a y * b y * c y)
      ((a x * b x) • C + c x • (a x • B + b x • A)) x := by
  exact (ha.mul hb).mul hc

#print axioms strict_sum_products
#print axioms strict_triple_product

end RectangularH3.ElevenCore
