import CoreFanIntrinsicRecord321
import CoreFanJointSplitReadout324

/-! Preserve the common joint denominator when replacing the ambient
graph entries by intrinsic coordinates. Scalar slot entries are kept
literally unchanged. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial
noncomputable section
variable {σ ν γ κ δ : Type*} [Fintype γ]

theorem fan_intrinsic_joint_numerator326
    (den : MvPolynomial (σ ⊕ ν) ℂ)
    (num : δ ⊕ γ → MvPolynomial (σ ⊕ ν) ℂ)
    (read : (γ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (g : (σ → ℂ) → γ → ℂ)
    (S : (σ → ℂ) → (ν → ℂ) →ₗ[ℂ] (δ → ℂ))
    (he : ∀ x, eval x den ≠ 0 →
      (∀ j, eval x (num (.inr j)) / eval x den = g (x ∘ Sum.inl) j) ∧
      (∀ i, eval x (num (.inl i)) / eval x den = S (x ∘ Sum.inl) (x ∘ Sum.inr) i)) :
    ∃ N : κ ⊕ δ → MvPolynomial (σ ⊕ ν) ℂ,
      ∀ x, eval x den ≠ 0 → ∀ i,
        fanSplitReadout324 (fun z => read (g z)) S x i = eval x (N i) / eval x den := by
  obtain ⟨P,hP⟩ := fan_linear_readout_denominator321 read den (fun j => num (.inr j))
  refine ⟨Sum.elim P (fun i => num (.inl i)),fun x hx i => ?_⟩
  obtain ⟨hg,hs⟩ := he x hx
  rcases i with i | i
  · change read (g (x ∘ Sum.inl)) i = eval x (P i) / eval x den
    rw [hP,funext hg]
  · exact (hs i).symm

#print axioms fan_intrinsic_joint_numerator326
end
end RectangularH3.FortyEight.SmallWide
