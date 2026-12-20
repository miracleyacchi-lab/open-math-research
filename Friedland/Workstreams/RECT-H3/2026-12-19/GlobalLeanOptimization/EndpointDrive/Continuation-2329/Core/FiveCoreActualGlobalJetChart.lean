import FiveCoreQuotientJetLift
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix Polynomial

variable {I J K : Type*}
variable [Fintype I] [Fintype J] [DecidableEq J]

/-- Polynomial quotient chart on the full ambient factor-deformation
space. In particular a factor velocity may leave its old physical
block. The initial quotient is preserved literally (determinant 1). -/
noncomputable def actualGlobalJetChart
    (P : Matrix K I ℂ) (L : Matrix J I ℂ) (R : Matrix I J ℂ[X]) :
    Matrix K I ℂ[X] :=
  let Pp := P.map (Polynomial.C : ℂ →+* ℂ[X])
  let Lp := L.map (Polynomial.C : ℂ →+* ℂ[X])
  let B := Lp * R
  B.det • Pp - Pp * R * B.adjugate * Lp

theorem actualGlobalJetChart_annihilate
    (P : Matrix K I ℂ) (L : Matrix J I ℂ) (R : Matrix I J ℂ[X]) :
    actualGlobalJetChart P L R * R = 0 := by
  let Pp := P.map (Polynomial.C : ℂ →+* ℂ[X])
  let Lp := L.map (Polynomial.C : ℂ →+* ℂ[X])
  let B := Lp * R
  change (B.det • Pp - Pp * R * B.adjugate * Lp) * R = 0
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc (Pp*R*B.adjugate) Lp R]
  change B.det • (Pp*R) - Pp*R*B.adjugate*B = 0
  rw [Matrix.mul_assoc (Pp*R) B.adjugate B, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one,sub_self]

theorem actualGlobalJetChart_eval_zero
    (P : Matrix K I ℂ) (L : Matrix J I ℂ) (R₀ : Matrix I J ℂ) (R : Matrix I J ℂ[X])
    (hr : R.map (Polynomial.evalRingHom 0) = R₀)
    (hP : P * R₀ = 0) (hL : L * R₀ = 1) :
    (actualGlobalJetChart P L R).map (Polynomial.evalRingHom 0) = P := by
  let f : ℂ[X] →+* ℂ := Polynomial.evalRingHom 0
  change R.map f = R₀ at hr
  let Pp := P.map (Polynomial.C : ℂ →+* ℂ[X])
  let Lp := L.map (Polynomial.C : ℂ →+* ℂ[X])
  let B := Lp * R
  have hLp : Lp.map f = L := by ext i j; simp [Lp,f]
  have hPp : Pp.map f = P := by ext i j; simp [Pp,f]
  have hB : B.map f = 1 := by
    dsimp only [B]
    rw [Matrix.map_mul,hLp,hr,hL]
  have hd : f B.det = 1 := by
    rw [f.map_det, RingHom.mapMatrix_apply,hB,Matrix.det_one]
  change (B.det • Pp - Pp * R * B.adjugate * Lp).map f = P
  have hscale : (B.det • Pp).map f = f B.det • Pp.map f := by
    apply Matrix.ext
    intro i j
    exact f.map_mul _ _
  rw [Matrix.map_sub f f.map_sub,hscale,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,
    hPp,hLp,hr,hd,hP,Matrix.zero_mul,Matrix.zero_mul,sub_zero,one_smul]

#print axioms actualGlobalJetChart_annihilate
#print axioms actualGlobalJetChart_eval_zero
end RectangularH3.FiveCorePoles.Cotangent
