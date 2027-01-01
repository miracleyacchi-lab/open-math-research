import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1
import Smaller

open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness648
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness800
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1800
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2048
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness729
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness900
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1089
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1296
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2025
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1000
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1331
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1584
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1728
