import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Embedding

namespace RectangularH3.G29OneTarget

/-- Choose an actual distinct outside label for each empty slot. This is a
choice from the unreserved original labels, not an extra source of points. -/
theorem fillers_from_spare_capacity {J : Type*} [DecidableEq J]
    (outside reserve : Finset J) (hSub : reserve ⊆ outside) {n : Nat}
    (h : n ≤ outside.card-reserve.card) :
    ∃ f : Fin n ↪ J, ∀ i, f i ∈ outside ∧ f i ∉ reserve := by
  rw [← Finset.card_sdiff_of_subset hSub] at h
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq h
  let e : Fin n ≃ S := (Finset.equivFinOfCardEq hc).symm
  refine ⟨e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => ?_⟩
  exact Finset.mem_sdiff.mp (hS (e i).property)

#print axioms fillers_from_spare_capacity
end RectangularH3.G29OneTarget
