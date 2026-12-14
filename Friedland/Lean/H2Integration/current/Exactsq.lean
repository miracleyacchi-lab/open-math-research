import Flatsq

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2

/-- Exact scope after substituting the first child's unconditional proof. -/
theorem remaining_iff : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ↔ H2 ∧ H3 := by
  constructor
  · intro h
    exact ⟨fun a m ha hw hc hx h5 h6 h7 _ => h a m ha hw hc hx h5 h6 h7,
      fun a m ha hw hc hx h5 h6 h7 _ => h a m ha hw hc hx h5 h6 h7⟩
  · rintro ⟨h₂,h₃⟩
    exact main OMA.solution h₂ h₃

#print axioms remaining_iff
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2
