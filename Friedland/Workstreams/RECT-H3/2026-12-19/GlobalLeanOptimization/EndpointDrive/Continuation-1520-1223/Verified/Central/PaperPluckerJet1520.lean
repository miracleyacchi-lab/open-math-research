import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import SharedSpineFixedPivotPrescribedJet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.PaperPencil
open Matrix Polynomial RectangularH3.SharedSpine

noncomputable section

variable {E H : Type} [Fintype H] [DecidableEq H]

/-- Exact ordered Pluecker coordinate on the physical frame. -/
def paperPlucker1520 (A : Matrix E H ℂ[X]) (s : H→E) : ℂ[X] :=
  (A.submatrix s id).det

/-- The ordered row replacement is a graph coordinate numerator.
This uses the same frame, not independent auxiliary Pluecker rows. -/
theorem paper_plucker_replace1520 (A : Matrix E H ℂ[X])
    (e : H→E) (z : E) (h : H) :
    paperPlucker1520 A (Function.update e h z)=
      (A*(A.submatrix e id).adjugate) z h := by
  classical
  let B := A.submatrix e id
  have he : A.submatrix (Function.update e h z) id=B.updateRow h (A z) := by
    ext i j
    by_cases hi : i=h
    · subst i; simp [B,Matrix.updateRow_apply]
    · simp [B,Matrix.updateRow_apply,hi,Function.update_of_ne]
  rw [paperPlucker1520,he,←Matrix.cramer_transpose_apply,Matrix.cramer_eq_adjugate_mulVec,
      ←Matrix.adjugate_transpose]
  change ((B.adjugate)ᵀ *ᵥ A z) h=_
  simp [Matrix.mulVec,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,mul_comm,B]

/-- At a normalized base pivot, the corrected first derivative of
a row-replacement minor is exactly the quotient movement coordinate
of the same physical kernel frame. -/
theorem paper_plucker_first_jet1520 (A : Matrix E H ℂ[X])
    (e : H→E) (hB : ((A.map (Polynomial.evalRingHom 0)).submatrix e id)=1)
    (z : E) (h : H) :
    let A0 := A.map (Polynomial.evalRingHom 0)
    let A1 := A.map (fun p=>p.coeff 1)
    let M := paperPlucker1520 A
    (M e).eval 0 = 1 ∧
    (M (Function.update e h z)).eval 0=A0 z h ∧
    (M (Function.update e h z)).coeff 1 -
      A0 z h*(M e).coeff 1 =
        A1 z h-(A0*(A1.submatrix e id)) z h := by
  classical
  dsimp only
  let A0 := A.map (Polynomial.evalRingHom 0)
  let A1 := A.map (fun p=>p.coeff 1)
  let B := A.submatrix e id
  let d := B.det
  let N := A*B.adjugate
  have hB0 : B.map (Polynomial.evalRingHom 0)=1 := hB
  have hd0 : d.eval 0=1 := by
    change (Polynomial.evalRingHom 0) B.det=1
    rw [(Polynomial.evalRingHom (0:ℂ)).map_det]
    change (B.map (Polynomial.evalRingHom 0)).det=1
    rw [hB0,Matrix.det_one]
  have hN0 : (N.map (Polynomial.evalRingHom 0))=A0 := by
    unfold N
    rw [Matrix.map_mul]
    have ha := (Polynomial.evalRingHom (0:ℂ)).map_adjugate B
    change B.adjugate.map (Polynomial.evalRingHom 0)=(B.map (Polynomial.evalRingHom 0)).adjugate at ha
    rw [ha,hB0,Matrix.adjugate_one,Matrix.mul_one]
  have hNB : N*B=d • A := by
    unfold N
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  have hprod (i j) :
      (N.map (Polynomial.evalRingHom 0) * B.map (fun p=>p.coeff 1)) i j +
      (N.map (fun p=>p.coeff 1) * B.map (Polynomial.evalRingHom 0)) i j =
      ((N*B) i j).coeff 1 := by
    have hh := congrFun (coeff_one_mv_original N (B.col j)) i
    exact hh.symm
  have hcoeff : (N z h).coeff 1 + (A0*(A1.submatrix e id)) z h =
      (A z h).coeff 1+d.coeff 1*(A z h).eval 0 := by
    have hh := hprod z h
    rw [hNB,hN0,hB0,Matrix.mul_one] at hh
    change _+(N z h).coeff 1=(d*A z h).coeff 1 at hh
    have hm : (d*A z h).coeff 1=d.eval 0*(A z h).coeff 1+d.coeff 1*(A z h).eval 0 := by
      rw [Polynomial.coeff_mul,←Polynomial.coeff_zero_eq_eval_zero,←Polynomial.coeff_zero_eq_eval_zero]
      change (∑ x∈Finset.antidiagonal (0+1),d.coeff x.1*(A z h).coeff x.2)=_
      rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
    rw [hm,hd0,one_mul] at hh
    rw [add_comm]
    exact hh
  have hread : (N z h).eval 0=A0 z h := by
    exact congrArg (fun M : Matrix E H ℂ=>M z h) hN0
  rw [paper_plucker_replace1520]
  change d.eval 0=1 ∧ (N z h).eval 0=A0 z h ∧
    (N z h).coeff 1-A0 z h*d.coeff 1=A1 z h-(A0*(A1.submatrix e id)) z h
  refine ⟨hd0,hread,?_⟩
  change (N z h).coeff 1-(A z h).eval 0*d.coeff 1=
    (A z h).coeff 1-(A0*(A1.submatrix e id)) z h
  linear_combination hcoeff

#print axioms paper_plucker_replace1520
#print axioms paper_plucker_first_jet1520
end
end RectangularH3.PaperPencil
