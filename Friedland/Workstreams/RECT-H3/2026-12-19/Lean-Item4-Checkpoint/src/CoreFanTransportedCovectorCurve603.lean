import CoreFanTransportedPhysicalCovector602
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Polynomial RectangularH3.Projective.MotionLift
noncomputable section

/-- Reading a raw polynomial covector on the actual moving physical
complement is polynomial, even though the quotient matrix is rational.
The original constant change of pair coordinates is included in the read. -/
theorem transported_covector_curve603 {a b p s k d r E : ℕ}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ[X])
    (N : Matrix (Fin a × Fin b) Unit ℂ[X]) :
    let G := pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    let L (t : ℂ) := pinnedHigherComplement602 e₁ e₂ e (fun j => (z j).eval t)
    let φ (t : ℂ) := dotProductEquiv ℂ (Fin a × Fin b) ((atParam N t).col ())
    ∀ y, ∃ p : ℂ[X],
      (∀ t, p.eval t=((φ t).comp G).comp (L t) y) ∧
      HasDerivAt (fun t => ((φ t).comp G).comp (L t) y) (p.coeff 1) 0 := by
  classical
  dsimp only
  intro y
  let β := e.trans (e₁.prodCongr e₂).symm
  let U : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
    Matrix.of fun i j => A₁ (e₁ i.1) (e₁ j.1)*A₂ (e₂ i.2) (e₂ j.2)
  let p : ℂ[X] := ∑ i, N i () * ∑ j, Polynomial.C (U i j) *
    ∑ l, z (.inr (β.symm j,l)) * Polynomial.C (y l)
  refine ⟨p,?_,?_⟩
  · intro t
    have hL (j : Fin a × Fin b) : pinnedHigherComplement602 e₁ e₂ e
        (fun i => (z i).eval t) y j=∑ l, (z (.inr (β.symm j,l))).eval t*y l := by
      rfl
    change p.eval t = ∑ i, (N i ()).eval t *
      ∑ j, U i j * pinnedHigherComplement602 e₁ e₂ e (fun j => (z j).eval t) y j
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,hL]
  · have hp (t : ℂ) :
        p.eval t = ((dotProductEquiv ℂ (Fin a × Fin b) ((atParam N t).col ())).comp
          (pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂))).comp
          (pinnedHigherComplement602 e₁ e₂ e (fun j => (z j).eval t)) y := by
      change p.eval t=∑ i, (N i ()).eval t *
        ∑ j, U i j * ∑ l, (z (.inr (β.symm j,l))).eval t*y l
      simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
    have h := p.hasDerivAt (0:ℂ)
    have hd : p.derivative.eval 0=p.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
      simp
    rw [hd] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => (hp t).symm))

#print axioms transported_covector_curve603
end
end RectangularH3.FortyEight.SmallWide
