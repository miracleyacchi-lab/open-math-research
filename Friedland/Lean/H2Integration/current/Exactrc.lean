import Flatrc

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2

/-- Exact scope after substituting the first child's unconditional proof. -/
theorem remaining_iff : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 ↔ H2 ∧ H3 := by
  constructor
  · intro h
    exact ⟨fun b c hb hs hc _ => h b c hb hs hc,
      fun b c hb hs hc _ => h b c hb hs hc⟩
  · rintro ⟨h₂,h₃⟩
    exact main OMA.solution h₂ h₃

#print axioms remaining_iff
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2
