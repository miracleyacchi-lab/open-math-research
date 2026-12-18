import ElevenUpperBounds
import ElevenUpperScalar

namespace RectangularH3.ElevenCore

/-- Arithmetic interface for ELEVEN §2. The critical deficit inequality
must be supplied by the shared critical-rank arithmetic. No geometric
dominance or SpanAt assertion is made by this theorem. -/
theorem upper_scalar_package (b c E : ℚ)
    (hb : 70 ≤ b) (hc : 2*(b+9)-5 ≤ c)
    (he : 3*b < E)
    (hcrit : E*(3*(b+9)-5) ≤ 11*b*(b+9)) :
    let Q := E/(b+9)
    let u := Q-1
    let U := (b+9)/(c-(b+9))
    Q+1+max U (1/u) < 6 ∧
    u/U-1 ≥ (14/(b+9))*(u^2-1) ∧
    Q^2/u < 6*(b-10)/(b-5) ∧
    E-13 ≤ 4*(b-6) := by
  dsimp only
  have hr := upper_ratio_bounds b E hb he hcrit
  have hU := upper_width_ratio b c hb hc
  have hu : 8/5 ≤ E/(b+9)-1 := le_of_lt hr.1
  have hu' : E/(b+9)-1 ≤ 8/3 := by linarith [hr.2]
  have hUp : 0 < (b+9)/(c-(b+9)) :=
    div_pos (by linarith) (by linarith)
  refine ⟨upper_small_contact _ _ _ (le_of_lt hr.2) hu hU, ?_, ?_, ?_⟩
  · exact upper_charge_transfer _ _ _ (by linarith) (by linarith)
      hUp hU (by linarith) (upper_concave_charge _ hu hu')
  · have h := upper_large_contact _ hu hu'
    have heq : E/(b+9)-1+1 = E/(b+9) := by ring
    rw [heq] at h
    exact lt_of_le_of_lt h (upper_eta b hb)
  · linarith [upper_height_bound b E hb hcrit]

#print axioms upper_scalar_package

end RectangularH3.ElevenCore
