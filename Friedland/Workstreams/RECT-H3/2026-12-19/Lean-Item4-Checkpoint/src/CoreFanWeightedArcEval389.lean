import CoreFanWeightedKernelArc381

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped Matrix Polynomial

theorem fan_weighted_kernel_eval389 {σ I J : Type*} [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) (q : σ → ℂ[X])
    (g : J → ℂ[X]) (h : A.map (eval₂Hom Polynomial.C q) *ᵥ g=0)
    (s : ℂ) :
    (A.map (eval (fun j => (q j).eval s))) *ᵥ (fun j => (g j).eval s)=0 := by
  have he (p : MvPolynomial σ ℂ) :
      (eval₂Hom Polynomial.C q p).eval s=eval (fun j => (q j).eval s) p := by
    change (Polynomial.evalRingHom s) (p.eval₂ Polynomial.C q)=_
    rw [eval₂_comp_left,show (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id ℂ by
      ext z; exact Polynomial.eval_C]
    rfl
  funext i
  have hi := congrArg (fun y : I → ℂ[X] => (y i).eval s) h
  simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,he,Pi.zero_apply,Polynomial.eval_zero] using hi

#print axioms fan_weighted_kernel_eval389
end RectangularH3.FortyEight.SmallWide
