import CoreFanHigherChartMatrix359
import Mathlib.Algebra.MvPolynomial.Monad

/-! Read an intrinsic chart through any fixed linear reader of the
physical matrices. The original scalar variables are left untouched;
no factorization of the scalar+graph polynomial is assumed. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
open scoped BigOperators
noncomputable section

def higherIntrinsicGuard379 {X I J : Type} [Fintype I] [DecidableEq I]
    (read : (I→ℂ) →ₗ[ℂ] (J→ℂ)) (G : MvPolynomial (X ⊕ J) ℂ) :
    MvPolynomial (X ⊕ I) ℂ :=
  bind₁ (Sum.elim (fun x => MvPolynomial.X (.inl x))
    (fun j => ∑ i : I, C (LinearMap.toMatrix' read j i) * MvPolynomial.X (.inr i))) G

theorem higherIntrinsicGuard_eval379 {X I J : Type} [Fintype I] [DecidableEq I]
    (read : (I→ℂ) →ₗ[ℂ] (J→ℂ)) (G : MvPolynomial (X ⊕ J) ℂ)
    (x : X → ℂ) (v : I → ℂ) :
    eval (Sum.elim x v) (higherIntrinsicGuard379 read G) =
      eval (Sum.elim x (read v)) G := by
  unfold higherIntrinsicGuard379
  let subst : X ⊕ J → MvPolynomial (X ⊕ I) ℂ :=
    Sum.elim (fun x => MvPolynomial.X (.inl x))
      (fun j => ∑ i : I, C (LinearMap.toMatrix' read j i) * MvPolynomial.X (.inr i))
  have hsubst : (fun z => eval (Sum.elim x v) (subst z)) = Sum.elim x (read v) := by
    funext z
    rcases z with z|z
    · exact eval_X _
    · simp only [subst,Sum.elim_inr,map_sum,map_mul,eval_C,eval_X]
      change (LinearMap.toMatrix' read).toLin' v z=read v z
      rw [Matrix.toLin'_toMatrix']
  change eval (Sum.elim x v) (bind₁ subst G)=_
  simpa only [aeval_eq_eval,hsubst,Function.comp_def] using aeval_bind₁ (Sum.elim x v) subst G

#print axioms higherIntrinsicGuard_eval379
end
end RectangularH3.FortyEight.SmallWide
