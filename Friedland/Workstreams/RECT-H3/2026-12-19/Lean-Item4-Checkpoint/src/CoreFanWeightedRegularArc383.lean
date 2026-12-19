import CoreFanWeightedKernelArc381

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial RectangularH3.Contact

/-- A physical identity known on a principal open containing the base
extends as a polynomial identity along a literal arc. -/
theorem fan_weighted_regular_arc_zero383 {σ : Type*}
    (P : (σ → ℂ) → Prop) (D : MvPolynomial σ ℂ)
    (hD : ∀ x, eval x D ≠ 0 → P x)
    (q : σ → Polynomial ℂ) (hbase : eval (fun i => (q i).eval 0) D ≠ 0)
    (F : Polynomial ℂ)
    (h : ∀ t : ℂ, P (fun i => (q i).eval t) → F.eval t=0) :
    F=0 := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let d := eval₂Hom Polynomial.C q D
  have hd : d ≠ 0 := by
    intro he
    exact hbase (by rw [← fan_weighted_eval_arc381 D q]; simp [d,he])
  apply (mul_eq_zero.mp (show F*d=0 from ?_)).resolve_right hd
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul,Polynomial.eval_zero]
  by_cases ht : d.eval t=0
  · rw [ht,mul_zero]
  · have hs : d.eval t = eval (fun i => (q i).eval t) D := by
      change (Polynomial.evalRingHom t) (D.eval₂ Polynomial.C q)=_
      rw [eval₂_comp_left,show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ by ext; exact Polynomial.eval_C]
      rfl
    rw [h t (hD _ (hs ▸ ht)),zero_mul]

#print axioms fan_weighted_regular_arc_zero383
end RectangularH3.FortyEight.SmallWide
