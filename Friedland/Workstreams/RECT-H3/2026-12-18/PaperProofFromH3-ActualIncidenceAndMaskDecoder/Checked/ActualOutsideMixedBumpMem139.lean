import ActualOutsideMixedBump139

/-! Pointwise linear fiber membership is preserved by the same averaging. -/
namespace RectangularH3.FortyEight.Mixed
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {G σ τ : Type*} [Group G] [Fintype G]

theorem mixedOrbitAverage_mem139 (act : G →* Equiv.Perm σ)
    (p : MvPolynomial σ ℂ) (W : τ → MvPolynomial σ ℂ)
    (z : σ → ℂ) (S : Submodule ℂ (τ → ℂ))
    (h : ∀ g : G, (fun t => eval (z ∘ act g) (W t)) ∈ S) :
    (fun t => eval z (mixedOrbitAverage139 act p W t)) ∈ S := by
  have he : (fun t => eval z (mixedOrbitAverage139 act p W t)) =
      ∑ g : G, eval (z ∘ act g) p • (fun t => eval (z ∘ act g) (W t)) := by
    funext t
    simp only [mixedOrbitAverage139,map_sum,eval_rename,map_mul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact S.sum_mem (fun g _ => S.smul_mem _ (h g))

#print axioms mixedOrbitAverage_mem139
end
end RectangularH3.FortyEight.Mixed
