import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped Polynomial
namespace RectangularH3.PaperArc65
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
noncomputable def evalM {a b : Type*} (t : K) (A : Matrix a b K[X]) : Matrix a b K :=
  A.map (Polynomial.evalRingHom t)
noncomputable def numer (C : Matrix I I K[X]) (Q : Matrix I J K[X]) : Matrix I J K[X] :=
  -(C.adjugate*Q)
noncomputable def arcAt (C : Matrix I I K[X]) (Q : Matrix I J K[X]) (t : K) : Matrix I J K :=
  (t/(C.det).eval t) • evalM t (numer C Q)
theorem eval_det (C : Matrix I I K[X]) (t : K) : (evalM t C).det=C.det.eval t :=
  ((Polynomial.evalRingHom t).map_det C).symm
theorem eval_adjugate (C : Matrix I I K[X]) (t : K) :
    evalM t C.adjugate=(evalM t C).adjugate :=
  (Polynomial.evalRingHom t).map_adjugate C
theorem eval_numer (C : Matrix I I K[X]) (Q : Matrix I J K[X]) (t : K) :
    evalM t (numer C Q)= -((evalM t C).adjugate*evalM t Q) := by
  calc
    _ = -evalM t (C.adjugate*Q) := by
      ext i j
      exact map_neg (Polynomial.evalRingHom t) _
    _ = -(evalM t C.adjugate*evalM t Q) := by
      congr 1
      exact Matrix.map_mul
    _ = _ := by rw [eval_adjugate]
theorem arc_solves (C : Matrix I I K[X]) (Q : Matrix I J K[X]) (t : K)
    (ht : C.det.eval t≠0) : evalM t C*arcAt C Q t+t • evalM t Q=0 := by
  have h : evalM t C*evalM t (numer C Q)= -(C.det.eval t • evalM t Q) := by
    rw [eval_numer,Matrix.mul_neg,←Matrix.mul_assoc,Matrix.mul_adjugate,
      Matrix.smul_mul,Matrix.one_mul,eval_det]
  rw [arcAt,Matrix.mul_smul,h,smul_neg,smul_smul,div_mul_cancel₀ _ ht,neg_add_cancel]
noncomputable def guardedDen (C : Matrix I I K[X]) (G : K[X]) : K[X] := C.det*G
noncomputable def guardedNumer (C : Matrix I I K[X]) (Q : Matrix I J K[X])
    (G : K[X]) (i : I) (j : J) : K[X] := numer C Q i j*G
theorem guarded_factors (C : Matrix I I K[X]) (G : K[X]) {t : K}
    (h : (guardedDen C G).eval t≠0) : C.det.eval t≠0 ∧ G.eval t≠0 := by
  simpa [guardedDen,Polynomial.eval_mul,mul_ne_zero_iff] using h
theorem guarded_origin_den (C : Matrix I I K[X]) (G : K[X])
    (hC : evalM 0 C=1) (hG : G.eval 0=1) : (guardedDen C G).eval 0=1 := by
  rw [guardedDen,Polynomial.eval_mul,hG,mul_one,←eval_det,hC,Matrix.det_one]
theorem guarded_origin_num (C : Matrix I I K[X]) (Q : Matrix I J K[X]) (G : K[X])
    (hC : evalM 0 C=1) (hG : G.eval 0=1) (i : I) (j : J) :
    (guardedNumer C Q G i j).eval 0= -(evalM 0 Q i j) := by
  rw [guardedNumer,Polynomial.eval_mul,hG,mul_one]
  change evalM 0 (numer C Q) i j=_
  rw [eval_numer,hC,Matrix.adjugate_one,Matrix.one_mul]
  rfl
theorem guarded_arc_eq (C : Matrix I I K[X]) (Q : Matrix I J K[X]) (G : K[X])
    {t : K} (ht : (guardedDen C G).eval t≠0) (i : I) (j : J) :
    (t/(guardedDen C G).eval t)*(guardedNumer C Q G i j).eval t=arcAt C Q t i j := by
  obtain ⟨hd,hg⟩ := guarded_factors C G ht
  rw [guardedDen,guardedNumer,Polynomial.eval_mul,Polynomial.eval_mul,arcAt]
  change t/(C.det.eval t*G.eval t)*((numer C Q i j).eval t*G.eval t) =
    (t/C.det.eval t)*(numer C Q i j).eval t
  field_simp [hd,hg]
#print axioms arc_solves
#print axioms guarded_origin_den
#print axioms guarded_origin_num
#print axioms guarded_arc_eq
end RectangularH3.PaperArc65
