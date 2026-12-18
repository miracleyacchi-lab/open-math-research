import SmallWideCoreChartJets153

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial
noncomputable section
variable {I J A : Type*}

def factorCurve153 (x u : ℂ) : P153 := C x + X * C u

def radialCurve153 (x u : A → I → ℂ) (y v : A → J → ℂ) : Matrix (I × J) A P153 :=
  Matrix.of fun ij l => factorCurve153 (x l ij.1) (u l ij.1) *
    factorCurve153 (y l ij.2) (v l ij.2)

theorem radialCurve_eval153 (x u : A → I → ℂ) (y v : A → J → ℂ)
    (t : ℂ) (ij : I × J) (l : A) :
    (radialCurve153 x u y v ij l).eval t =
      (x l ij.1 + t * u l ij.1) * (y l ij.2 + t * v l ij.2) := by
  simp [radialCurve153,factorCurve153]
  ring

theorem radialCurve_atZero153 (x u : A → I → ℂ) (y v : A → J → ℂ)
    (ij : I × J) (l : A) :
    atZero153 (radialCurve153 x u y v) ij l = x l ij.1 * y l ij.2 := by
  simpa [atZero153] using radialCurve_eval153 x u y v 0 ij l

theorem radialCurve_jet153 (x u : A → I → ℂ) (y v : A → J → ℂ)
    (ij : I × J) (l : A) :
    jet153 (radialCurve153 x u y v) ij l =
      u l ij.1 * y l ij.2 + x l ij.1 * v l ij.2 := by
  simp [jet153,radialCurve153,factorCurve153,Polynomial.derivative_mul,add_comm]

#print axioms radialCurve_jet153
end
end RectangularH3.FortyEight.SmallWide
