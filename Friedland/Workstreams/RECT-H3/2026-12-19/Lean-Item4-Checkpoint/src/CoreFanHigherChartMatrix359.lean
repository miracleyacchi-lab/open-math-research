import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Reading a physical plane in its normalized affine graph chart is
invariant under source-basis changes and rational in its literal matrix. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {Q V S : Type} [Fintype Q] [Fintype V] [DecidableEq V]

def higherChartRead359 (R : Matrix Q Q ℂ) (P : Matrix V Q ℂ) (M : Matrix Q V ℂ) :
    Matrix Q V ℂ :=
  R*M*(P*M)⁻¹

theorem higherChartRight359 (R : Matrix Q Q ℂ) (P : Matrix V Q ℂ) (M : Matrix Q V ℂ)
    (A : Matrix V V ℂ) (hA : IsUnit A.det) :
    higherChartRead359 R P (M*A) = higherChartRead359 R P M := by
  unfold higherChartRead359
  rw [←Matrix.mul_assoc P M A,Matrix.mul_inv_rev,←Matrix.mul_assoc R M A,
    ←Matrix.mul_assoc (R*M*A) A⁻¹ (P*M)⁻¹,Matrix.mul_nonsing_inv_cancel_right A (R*M) hA]

theorem higherChartEval359 (R : Matrix Q Q ℂ) (P : Matrix V Q ℂ)
    (N : Matrix Q V (MvPolynomial S ℂ)) (u : S → ℂ) (i : Q) (j : V) :
    let T := (P.map C)*N
    let num := ((R.map C)*N*T.adjugate : Matrix Q V (MvPolynomial S ℂ)) i j
    let B := N.map (eval u)
    eval u T.det = (P*B).det ∧
    eval u num / eval u T.det = higherChartRead359 R P B i j := by
  classical
  let f := eval u
  let A := P.map C * N
  let B := N.map f
  have hP : (P.map C).map f = P := by ext i j; simp [f]
  have hR : (R.map C).map f = R := by ext i j; simp [f]
  have hA : A.map f = P*B := by unfold A; rw [Matrix.map_mul,hP]
  have hd : f A.det = (P*B).det := by rw [f.map_det]; exact congrArg Matrix.det hA
  have hj : A.adjugate.map f = (P*B).adjugate := by
    change f.mapMatrix A.adjugate = _
    rw [f.map_adjugate]
    exact congrArg Matrix.adjugate hA
  have hn : (R.map C*N*A.adjugate : Matrix Q V (MvPolynomial S ℂ)).map f = R*B*(P*B).adjugate := by
    rw [Matrix.map_mul, Matrix.map_mul, hR,hj]
  refine ⟨hd,?_⟩
  change f ((R.map C*N*A.adjugate : Matrix Q V (MvPolynomial S ℂ)) i j) / f A.det = higherChartRead359 R P B i j
  have hne := congrFun (congrFun hn i) j
  change f ((R.map C*N*A.adjugate : Matrix Q V (MvPolynomial S ℂ)) i j) = _ at hne
  rw [hd,hne,higherChartRead359,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul]
  simp [div_eq_mul_inv,mul_comm]

#print axioms higherChartRight359
#print axioms higherChartEval359
end
end RectangularH3.FortyEight.SmallWide
