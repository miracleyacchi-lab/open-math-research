import PacketLimit
namespace RectangularH3.G59
noncomputable section

/-- The actual donor relations and base lifts are sufficient for a single
common nonzero specialization, even if base shifts themselves are not
among the known fixed columns. -/
theorem limit_repair {I J K : Type*} [Fintype K]
    (S : ℂ → Submodule ℂ (K → ℂ))
    (base shift : I → K → ℂ) (residual : J → K → ℂ)
    (hactual : ∀ i η, η ≠ 0 → base i + η • shift i ∈ S η)
    (hres : ∀ j η, η ≠ 0 → η • residual j ∈ S η)
    (hfull : Submodule.span ℂ (Set.range base) ⊔ Submodule.span ℂ (Set.range residual) = ⊤) :
    ∃ η : ℂ, η ≠ 0 ∧ S η = ⊤ := by
  apply Packet.exists_top
  apply top_unique
  rw [← hfull]
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Packet.leading_mem (hactual i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Packet.constant_mem
    intro η hη
    have hh := (S η).smul_mem η⁻¹ (hres j η hη)
    simpa only [inv_smul_smul₀ hη] using hh
#print axioms limit_repair
end
end RectangularH3.G59
