import CenteredExterior110

/-! Instantiate the filler count by the actual exterior set and its already
reserved labels. The paper inequality is derivative budget D ≥ K E - N. -/
namespace RectangularH3.Centered
open scoped BigOperators

theorem fill_unreserved_demand111 {e k r : ℕ} (load : Fin e → ℕ)
    (cap : ∀ h, load h ≤ k) (outside reserved : Finset (Fin r))
    (hsub : reserved ⊆ outside) (D : ℕ)
    (account : (∑ h, load h) = reserved.card + D)
    (demand : e*k ≤ outside.card + D) :
    ∃ lab : (Σ h : Fin e, Fin (k-load h)) ↪ Fin r,
      (∀ j, lab j ∈ outside) ∧ (∀ j, lab j ∉ reserved) := by
  have he := Finset.card_sdiff_add_card_eq_card hsub
  have avail : e*k ≤ (∑ h, load h)+(outside \ reserved).card := by omega
  obtain ⟨lab,hl⟩ := allocate_exterior110 load cap (outside \ reserved) avail
  exact ⟨lab, (fun j => (Finset.mem_sdiff.mp (hl j)).1),
    (fun j => (Finset.mem_sdiff.mp (hl j)).2)⟩

#print axioms fill_unreserved_demand111
end RectangularH3.Centered
