import CoreFanRecordStrictJac303

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Filter
open scoped Topology

/-- Literal readback on a joint principal open supplies the equality of
germs required when differentiating on that very open. -/
theorem physical_readback_principal_germ413
    {σ τ : Type*} [Fintype σ]
    (D G : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ)
    (literal : (σ → ℂ) → τ → ℂ)
    (h : ∀ x, eval x D ≠ 0 → eval x G ≠ 0 →
      literal x = fun i => eval x (A i) / eval x D)
    (x : σ → ℂ) (hd : eval x D ≠ 0) (hg : eval x G ≠ 0) :
    (fun y i => eval y (A i) / eval y D) =ᶠ[𝓝 x] literal := by
  have near_nonzero (Q : MvPolynomial σ ℂ) (hq : eval x Q ≠ 0) :
      ∀ᶠ y in 𝓝 x, eval y Q ≠ 0 := by
    obtain ⟨J,hJ,_,_⟩ := fan_rational_record_strictJac303
      (1 : MvPolynomial σ ℂ) (fun _ : Unit => Q) x (by simp)
    have hCont : ContinuousAt (fun y => eval y Q) x := by
      have hc := (continuous_apply ()).continuousAt.comp hJ.continuousAt
      simp only [map_one,div_one] at hc
      exact hc
    exact hCont.eventually_ne hq
  filter_upwards [near_nonzero D hd,near_nonzero G hg] with y hy hy'
  exact (h y hy hy').symm

#print axioms physical_readback_principal_germ413
end RectangularH3.FortyEight.SmallWide
