import PaperPluckerJet1520
import PaperLambdaExtend1520

namespace RectangularH3.PaperPencil
open Matrix Polynomial
noncomputable section
variable {E H D : Type} [Fintype E] [Fintype H] [DecidableEq H] [Fintype D]

/-- The actual lambda base dual to independent row-replacement
directions of the same normalized support frame. -/
def paperLambdaBase1550 (A0 : Matrix E H ℂ) (row : H→E) (alpha : D→E×H)
    (d : D) (s : H→E) : ℂ := by
  classical
  exact (if s=Function.update row (alpha d).2 (alpha d).1 then 1 else 0)
    -A0 (alpha d).1 (alpha d).2*(if s=row then 1 else 0)

omit [Fintype D] in
theorem paperLambdaBase_pair1550 (A0 : Matrix E H ℂ) (row : H→E) (alpha : D→E×H)
    (d : D) (m : (H→E)→ℂ) :
    ∑s,paperLambdaBase1550 A0 row alpha d s*m s=
      m (Function.update row (alpha d).2 (alpha d).1)-A0 (alpha d).1 (alpha d).2*m row := by
  classical
  simp only [paperLambdaBase1550,sub_mul,mul_assoc,Finset.sum_sub_distrib]
  rw [←Finset.mul_sum]
  simp

omit [Fintype D] in
/-- Consume the actual quotient jet of the original support frame
and solve the prescribed lambda jets exactly, not merely scalar
recurrence.  The same polynomial frame V is used throughout. -/
theorem paper_native_lambda_jets1550
    (V : Matrix E H ℂ[X]) (A0 : Matrix E H ℂ)
    (row : H→E) (alpha : D→E×H)
    (hA : V.map (Polynomial.evalRingHom 0)=A0)
    (hV : A0.submatrix row _root_.id=1)
    (v : D×(H→E)→ℂ)
    (hx : ∀d,(V (alpha d).1 (alpha d).2).coeff 1-
      (A0*(V.map (fun q=>q.coeff 1)).submatrix row _root_.id) (alpha d).1 (alpha d).2 =
      -(∑s,v (d,s)*(A0.submatrix s _root_.id).det)) :
    ∃ l : D→(H→E)→ℂ[X],
      (∀d,∑s,l d s*paperPlucker1520 V s=0) ∧
      (∀d s,(l d s).eval 0=paperLambdaBase1550 A0 row alpha d s) ∧
      ∀d s,(l d s).coeff 1=v (d,s) := by
  classical
  let M := paperPlucker1520 V
  have hVnorm : ((V.map (Polynomial.evalRingHom 0)).submatrix row _root_.id)=1 := hA.symm ▸ hV
  have hm0 (s : H→E) : (M s).eval 0=(A0.submatrix s _root_.id).det := by
    change (Polynomial.evalRingHom 0) (V.submatrix s _root_.id).det=_
    rw [(Polynomial.evalRingHom (0:ℂ)).map_det]
    change ((V.map (Polynomial.evalRingHom 0)).submatrix s _root_.id).det=_
    rw [hA]
  have hJ (d : D) := paper_plucker_first_jet1520 V row hVnorm (alpha d).1 (alpha d).2
  have hd0 : (M row).eval 0=1 := by rw [hm0,hV,Matrix.det_one]
  have hl0 (d : D) : ∑ s,paperLambdaBase1550 A0 row alpha d s*(M s).eval 0=0 := by
    rw [paperLambdaBase_pair1550]
    have he := (hJ d).2.1
    change (M (Function.update row (alpha d).2 (alpha d).1)).eval 0=
      V.map (Polynomial.evalRingHom 0) (alpha d).1 (alpha d).2 at he
    rw [he,hA,hd0,mul_one,sub_self]
  have hl1 (d : D) :
      ∑ s,paperLambdaBase1550 A0 row alpha d s*(M s).coeff 1+
        ∑ s,v (d,s)*(M s).eval 0=0 := by
    rw [paperLambdaBase_pair1550]
    have hj := (hJ d).2.2
    change (M (Function.update row (alpha d).2 (alpha d).1)).coeff 1-
      V.map (Polynomial.evalRingHom 0) (alpha d).1 (alpha d).2*(M row).coeff 1=
      (V (alpha d).1 (alpha d).2).coeff 1-
        (V.map (Polynomial.evalRingHom 0)*(V.map (fun q=>q.coeff 1)).submatrix row _root_.id) (alpha d).1 (alpha d).2 at hj
    rw [hA] at hj
    rw [hj,hx]
    simp only [hm0,neg_add_cancel]
  exact paper_lambda_actual_extend1520 M row hd0 (paperLambdaBase1550 A0 row alpha)
    (fun d s=>v (d,s)) hl0 hl1

#print axioms paperLambdaBase_pair1550
#print axioms paper_native_lambda_jets1550
end
end RectangularH3.PaperPencil
