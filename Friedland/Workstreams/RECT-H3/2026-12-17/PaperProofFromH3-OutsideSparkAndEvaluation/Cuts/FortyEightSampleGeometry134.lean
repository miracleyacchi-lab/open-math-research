import FortyEightWideRank134
import FortyEightCorrelatedEval134

/-! The actual one-sample estimate which is averaged in FORTYEIGHT §3.
No echelon, pivot, product-rank, or evaluation-rank hypothesis remains.
The paper's joint position and algebraically independent over the owner
base coordinates still have to be constructed at the chosen format. -/
namespace RectangularH3.FortyEight
open Module Submodule Set
noncomputable section

variable {K E A I : Type*} [CommRing K] [Field E] [Infinite E] [Algebra K E]
  [Fintype I] [Fintype A] {n q₀ a₀ : ℕ}

theorem actual_correlated_sample134 (q : Fin (n+1) → ℕ)
    (parent : ∀ t, Fin (q t) → A → K)
    (hParent : ∀ t, LinearIndependent E (evalParentForms134 (E := E) parent t))
    (s : ∀ t, Fin q₀ ↪ Fin (q t))
    (hi : JointPrefix133 a₀ (fun t j => evalParentForms134 (E := E) parent t (s t j)))
    (hqa : q₀ ≤ a₀)
    (C : Fin (n+1) → Submodule E (Dual E (A → E)))
    (hC : ∀ t, C t ≤ span E (range (evalParentForms134 (E := E) parent t)))
    (z : I → A → E) (hz : AlgebraicIndependent K (fun a : I × A => z a.1 a.2))
    (Q : ℕ) (hQ : ∀ t, q t ≤ Q) :
    let h := ∑ t, (q t - finrank E (C t))
    let B := (lowChoices132 (n+1) q₀ a₀).card
    let Bprev := (lowChoices132 n q₀ a₀).card
    min (B - Bprev*h) (Fintype.card I - Q*h) ≤
      finrank E ((productSpace C).map (evaluationOn27 z)) := by
  dsimp only
  have hr := actual_wide_cut_rank134 (evalParentForms134 (E := E) parent) hParent s hi hqa C hC
  have he := actual_cut_evaluation134 q parent hParent C hC z hz
  apply le_trans ?_ he
  apply min_le_min
  · omega
  · apply Nat.sub_le_sub_left
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hl : finrank E (C t) ≤ q t := by
      have h := Submodule.finrank_mono (hC t)
      rwa [finrank_span_eq_card (hParent t),Fintype.card_fin] at h
    have hm := Nat.mul_le_mul_left (q t-finrank E (C t)) (hl.trans (hQ t))
    simpa only [Nat.mul_comm Q] using hm

#print axioms actual_correlated_sample134
end
end RectangularH3.FortyEight
