import PacketLimit

namespace RectangularH3.MatchingCaseThree
open RectangularH3.Packet

/-- Genuine simultaneous rank survives the matching limit. The rows have
already been multiplied by the matched scale, so their unmatched parts
are the terms vanishing at zero. No separate-witness gluing is used. -/
theorem matching_isolation {I J : Type*} [Fintype I]
    (matched unmatched : J → I → ℂ)
    (h : Submodule.span ℂ (Set.range matched) = ⊤) :
    ∃ δ : ℂ, δ ≠ 0 ∧
      Submodule.span ℂ (Set.range fun j => matched j + δ • unmatched j) = ⊤ := by
  let S (δ : ℂ) := Submodule.span ℂ (Set.range fun j => matched j + δ • unmatched j)
  have hS : limitRows S = ⊤ := by
    apply top_unique
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact leading_mem (w:=unmatched j) fun δ _ =>
      Submodule.subset_span ⟨j,rfl⟩
  exact exists_top hS

#print axioms matching_isolation
end RectangularH3.MatchingCaseThree
