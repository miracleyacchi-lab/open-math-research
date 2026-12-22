import SharedSpineFixedPLiteralVander1616

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module

set_option maxHeartbeats 800000 in
/-- Literal block/Vandermonde proof of the projected directness premise,
using the entire proved pencil annihilator, before changing to the fixed P. -/
theorem batch_literal_projected_annihilators_direct
    {K D : Type} [Field K] [Fintype D] [DecidableEq D] {t : ℕ}
    (n : D → ℕ) (lam : Fin t → K) (hlam : Function.Injective lam)
    (hlen : ∀ g, t ≤ n g+1)
    (φ : Fin t → Dual K (BatchCoreOutput K n))
    (hAnn : ∀ i y, φ i (batchCoreFp n y - lam i • batchCoreF0 n y) = 0)
    (hSum : ∑ i, (φ i).comp (batchCoreF0 n) = 0) :
    φ = 0 := by
  classical
  have hs (i : Fin t) :
      ∃ c : D → K, (∑ g, c g • batchLiteralCovector n (lam i) g) = φ i := by
    exact (Submodule.mem_span_range_iff_exists_fun K).mp
      ((batch_first_pencil_annihilator_exact n (lam i) (φ i)).mp (hAnn i))
  choose c hc using hs
  have hzero (g : D) : ∀ i, c i g = 0 := by
    apply batch_literal_vandermonde_coefficients1616 lam hlam
    intro j
    let j' : Fin (n g+1) := Fin.castLE (hlen g) j
    have hz := LinearMap.congr_fun hSum (Pi.single g (Pi.single j' 1))
    have hφ (i : Fin t) :
        φ i (batchCoreF0 n (Pi.single g (Pi.single j' 1))) = c i g * lam i ^ j.val := by
      rw [← hc i]
      exact batchLiteralCovector_sum_coordinate1616 n (lam i) g j' (c i)
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      hφ] using hz
  funext i
  rw [← hc i]
  simp [hzero]

#print axioms batch_literal_projected_annihilators_direct
end RectangularH3.SharedSpine
