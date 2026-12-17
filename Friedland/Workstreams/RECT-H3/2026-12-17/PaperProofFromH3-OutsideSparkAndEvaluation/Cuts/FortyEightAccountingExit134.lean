import FortyEightRateCert134
import FortyEightMixedExit133

/-! Connect the genuine finite-sample exit with the box contradiction.
The minimizing dimension and rank profile may depend on d, exactly as
in MIXED_GROWTH. One choice must serve all bounds for any fixed d. -/
namespace RectangularH3.FortyEight
noncomputable section

def BoxGrowthInput134 (n b : ℕ) (rho T cost P : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d^n*rho < distinctProbability133 ℝ n b*T →
    ∃ (v : ℝ) (f : (Fin n → Fin b) → ℝ),
      (∀ x, 0 ≤ f x) ∧
      T*(v/rho)-cost ≤ ownerSampleMean133 (fun e => f e) ∧
      allOwnerMean133 f ≤ d^n*v ∧
      d*(rho-v) ≤ P/(b : ℝ)

theorem mixed_necessary_of_growth134 {n b : ℕ} {rho T cost P : ℝ}
    (hb : 0 < b) (hnb : n ≤ b) (hRho : 0 < rho)
    (h : BoxGrowthInput134 n b rho T cost P) :
    MixedNecessary134 n rho (distinctProbability133 ℝ n b) T cost (P/((b : ℝ)*rho)) := by
  intro d hd hGap
  obtain ⟨v,f,h0,hT,hIter,hMin⟩ := h d hd hGap
  exact fortyEight_sample_exit133 hb hnb f h0 hd hRho hGap hT hIter hMin

theorem box_growth_excludes134 {c : MixedRow134} (hc : c.OK)
    {b : ℕ} (hb : 0 < b) (hnb : c.n ≤ b)
    {scale rho T cost P : ℝ} (hs : 0 < scale) (hRho0 : 0 < rho)
    (hRho : rho ≤ c.rho.val*scale) (hPi : c.pi.val ≤ distinctProbability133 ℝ c.n b)
    (hT : c.T.val*scale ≤ T) (hCost : cost ≤ c.cost.val*scale)
    (hRight : P/((b : ℝ)*rho) ≤ c.right.val) :
    ¬ BoxGrowthInput134 c.n b rho T cost P :=
  fun h => mixedRow_excludes134 hc hs hRho hPi hT hCost hRight
    (mixed_necessary_of_growth134 hb hnb hRho0 h)

#print axioms mixed_necessary_of_growth134
#print axioms box_growth_excludes134
end
end RectangularH3.FortyEight
