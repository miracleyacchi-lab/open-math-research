import SmallWideCoreChartOpen151
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial
noncomputable section
variable {r s w : ℕ}

abbrev P153 := Polynomial ℂ

def atZero153 {m n : Type*} (P : Matrix m n P153) : Matrix m n ℂ :=
  P.map (Polynomial.evalRingHom 0)

def jet153 {m n : Type*} (P : Matrix m n P153) : Matrix m n ℂ :=
  P.map fun f => f.derivative.eval 0

theorem jet_mul153 {m n p : Type*} [Fintype n]
    (U : Matrix m n P153) (V : Matrix n p P153) :
    jet153 (U * V) = jet153 U * atZero153 V + atZero153 U * jet153 V := by
  ext i j
  simp [jet153, atZero153, Matrix.mul_apply, Polynomial.eval_finsetSum,
    Polynomial.derivative_mul, Finset.sum_add_distrib, add_comm]

private theorem eval_mul153 {m n p : Type*} [Fintype n]
    (U : Matrix m n P153) (V : Matrix n p P153) :
    atZero153 (U * V) = atZero153 U * atZero153 V := by
  simp only [atZero153, Matrix.map_mul]

def coreProjector153 (B : Matrix (Fin s) (Fin r) P153) (J : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin s) (Fin s) P153 :=
  let A := J.map Polynomial.C * B
  A.det • 1 - B * A.adjugate * J.map Polynomial.C

theorem coreProjector_mul153 (B : Matrix (Fin s) (Fin r) P153)
    (J : Matrix (Fin r) (Fin s) ℂ) : coreProjector153 B J * B = 0 := by
  unfold coreProjector153
  dsimp only
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, sub_self]

theorem coreProjector_atZero153 (B : Matrix (Fin s) (Fin r) P153)
    (J : Matrix (Fin r) (Fin s) ℂ) (hJ : J * atZero153 B = 1) :
    atZero153 (coreProjector153 B J) = 1 - atZero153 B * J := by
  let f := Polynomial.evalRingHom (0 : ℂ)
  let A := J.map Polynomial.C * B
  change (A.det • (1 : Matrix (Fin s) (Fin s) P153) - B * A.adjugate * J.map Polynomial.C).map f =
    1 - B.map f * J
  have hc : (J.map Polynomial.C).map f = J := by
    ext i j
    simp [f]
  have ha : A.map f = 1 := by
    rw [show A = _ from rfl, Matrix.map_mul, hc]
    exact hJ
  have hd : f A.det = 1 := by
    calc
      f A.det = (A.map f).det := f.map_det A
      _ = 1 := by rw [ha, Matrix.det_one]
  have hA : A.adjugate.map f = 1 := by
    change f.mapMatrix A.adjugate = 1
    rw [f.map_adjugate]
    change (A.map f).adjugate = 1
    rw [ha, Matrix.adjugate_one]
  rw [Matrix.map_sub f f.map_sub, Matrix.map_smul' f _ _ f.map_mul,
    Matrix.map_one, hd, one_smul, Matrix.map_mul, Matrix.map_mul, hA, hc, Matrix.mul_one] <;> simp

/-- All compatible quotient velocities occur as derivatives of exact
polynomial sections on a genuine product curve; no rational gauge lift
or assumption that compatible velocities are integrable. -/
theorem core_polynomial_jet153 (B : Matrix (Fin s) (Fin r) P153)
    (J : Matrix (Fin r) (Fin s) ℂ) (F Q : Matrix (Fin w) (Fin s) ℂ)
    (hJ : J * atZero153 B = 1)
    (hF : F * atZero153 B = 0)
    (hQ : Q * atZero153 B + F * jet153 B = 0) :
    ∃ W : Matrix (Fin w) (Fin s) P153,
      atZero153 W = F ∧ W * B = 0 ∧ jet153 W = Q := by
  let P := coreProjector153 B J
  let W₀ := F.map Polynomial.C * P
  have hP := coreProjector_atZero153 B J hJ
  have hPB : P * B = 0 := coreProjector_mul153 B J
  have hW₀B : W₀ * B = 0 := by simp [W₀,Matrix.mul_assoc,hPB]
  have hW₀ : atZero153 W₀ = F := by
    rw [show atZero153 W₀ = F * atZero153 P by
      rw [show W₀ = _ from rfl, eval_mul153]
      congr 1
      ext i j
      simp [atZero153]]
    rw [show atZero153 P = _ from hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hF, Matrix.zero_mul, sub_zero]
  have hz : jet153 W₀ * atZero153 B + F * jet153 B = 0 := by
    have hh := jet_mul153 W₀ B
    rw [hW₀,hW₀B] at hh
    simpa [jet153] using hh.symm
  let D := Q - jet153 W₀
  have hD : D * atZero153 B = 0 := by
    change (Q - jet153 W₀) * atZero153 B = 0
    rw [Matrix.sub_mul, sub_eq_zero]
    exact add_right_cancel (hQ.trans hz.symm)
  let W₁ := D.map Polynomial.C * P
  have hW₁B : W₁ * B = 0 := by simp [W₁,Matrix.mul_assoc,hPB]
  have hW₁ : atZero153 W₁ = D := by
    rw [show atZero153 W₁ = D * atZero153 P by
      rw [show W₁ = _ from rfl, eval_mul153]
      congr 1
      ext i j
      simp [atZero153]]
    rw [show atZero153 P = _ from hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hD, Matrix.zero_mul, sub_zero]
  refine ⟨W₀ + (Polynomial.X : P153) • W₁, ?_, ?_, ?_⟩
  · ext i j
    simpa [atZero153] using congrFun (congrFun hW₀ i) j
  · rw [Matrix.add_mul, hW₀B, Matrix.smul_mul, hW₁B, smul_zero, add_zero]
  · ext i j
    have h := congrFun (congrFun hW₁ i) j
    change (W₁ i j).eval 0 = Q i j - (W₀ i j).derivative.eval 0 at h
    change ((W₀ i j) + Polynomial.X * W₁ i j).derivative.eval 0 = Q i j
    simp [Polynomial.derivative_mul,h]

theorem core_jet_actual_deriv153 (W : Matrix (Fin w) (Fin s) P153) (i : Fin w) (j : Fin s) :
    HasDerivAt (fun t => (W i j).eval t) (jet153 W i j) 0 :=
  (W i j).hasDerivAt 0

#print axioms core_polynomial_jet153
#print axioms core_jet_actual_deriv153
end
end RectangularH3.FortyEight.SmallWide
