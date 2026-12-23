import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import SharedSpineFixedPivotPrescribedJet
import Mathlib.Tactic.Ring

namespace RectangularH3.PaperPencil
open Polynomial Matrix

/-- The genuine D0 lambda forms are extended simultaneously on the
same polynomial Pluecker vector.  At the chosen base the normalizing
pivot coefficient is 1.  A prescribed lambda first jet is realized
if the actual support jet supplies precisely the linear condition
from differentiating the original pairing. -/
theorem paper_lambda_actual_extend1520
    {S D : Type} [Fintype S] [DecidableEq S]
    (M : S→ℂ[X]) (s₀ : S) (hpiv : (M s₀).eval 0=1)
    (lam v : D→S→ℂ)
    (h0 : ∀d,∑ s,lam d s*(M s).eval 0=0)
    (h1 : ∀d,∑ s,lam d s*(M s).coeff 1+∑ s,v d s*(M s).eval 0=0) :
    ∃ C : D→S→ℂ[X],
      (∀ d,∑ s,C d s*M s=0) ∧ (∀d s,(C d s).eval 0=lam d s) ∧
      ∀d s,(C d s).coeff 1=v d s := by
  classical
  let q := M s₀
  let q1 := q.coeff 1
  let a (d : D) (s : S) : ℂ[X] := Polynomial.C (lam d s) +
    Polynomial.X*Polynomial.C (v d s-q1*lam d s)
  let t (d : D) := ∑ s,a d s*M s
  let C (d : D) (s : S) := q*a d s - if s=s₀ then t d else 0
  have ha0 (d : D) (s : S) : (a d s).eval 0=lam d s := by simp [a]
  have ha1 (d : D) (s : S) : (a d s).coeff 1=v d s-q1*lam d s := by
    simp [a,Polynomial.coeff_X_mul]
  have hmul (u w : ℂ[X]) : (u*w).coeff 1=u.eval 0*w.coeff 1+u.coeff 1*w.eval 0 := by
    rw [Polynomial.coeff_mul,←Polynomial.coeff_zero_eq_eval_zero,←Polynomial.coeff_zero_eq_eval_zero]
    change (∑ x∈Finset.antidiagonal (0+1),u.coeff x.1*w.coeff x.2)=_
    rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  have ht0 (d : D) : (t d).eval 0=0 := by
    simp only [t,Polynomial.eval_finsetSum,Polynomial.eval_mul,ha0,h0]
  have ht1 (d : D) : (t d).coeff 1=0 := by
    simp only [t,Polynomial.finsetSum_coeff,hmul,ha0,ha1,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have hq : ∑ s,q1*lam d s*(M s).eval 0=0 := by
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum,h0,mul_zero]
    rw [hq,sub_zero,h1]
  refine ⟨C,?_,?_,?_⟩
  · intro d
    change (∑s,(q*a d s-(if s=s₀ then t d else 0))*M s)=0
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    have hsum1 : ∑ s,q*a d s*M s=q*t d := by
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum]
    have hsum2 : ∑ s,(if s=s₀ then t d else 0)*M s=t d*q := by
      rw [Finset.sum_eq_single s₀]
      · simp [q]
      · intro s _ hs
        simp [hs]
      · simp
    rw [hsum1,hsum2,mul_comm,sub_self]
  · intro d s
    simp only [C,Polynomial.eval_sub,Polynomial.eval_mul,ha0]
    change q.eval 0*lam d s-(if s=s₀ then t d else 0).eval 0=lam d s
    rw [show q.eval 0=1 from hpiv,one_mul]
    by_cases hs : s=s₀ <;> simp [hs,ht0]
  · intro d s
    simp only [C,Polynomial.coeff_sub,hmul,ha0,ha1]
    change q.eval 0*(v d s-q1*lam d s)+q1*lam d s-(if s=s₀ then t d else 0).coeff 1=v d s
    rw [show q.eval 0=1 from hpiv,one_mul]
    by_cases hs : s=s₀ <;> simp [hs,ht1]

#print axioms paper_lambda_actual_extend1520
end RectangularH3.PaperPencil
