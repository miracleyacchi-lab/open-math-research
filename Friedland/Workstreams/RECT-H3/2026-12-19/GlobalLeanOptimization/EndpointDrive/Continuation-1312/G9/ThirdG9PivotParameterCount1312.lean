import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9
variable {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]

/-- Exactly the two nonoverlapping lists of independent coordinate slots,
omitting the prescribed normalization at the marked entry. -/
theorem normalized_pivot_parameter_count (r : P ↪ I) (u : P) (j : J) :
    Nonempty
      (({p : P × J // p ≠ (u,j)} ⊕ ({i : I // i ∉ Set.range r} × P)) ≃
       Fin (Fintype.card P * (Fintype.card I + Fintype.card J - Fintype.card P) - 1)) := by
  classical
  have hs : Fintype.card {p : P × J // p = (u,j)} = 1 := by
    let _ : Unique {p : P × J // p = (u,j)} :=
      ⟨⟨(u,j),rfl⟩, fun p => Subtype.ext p.property⟩
    exact Fintype.card_unique
  have hpos : 0 < Fintype.card P * Fintype.card J := by
    exact Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨u⟩) (Fintype.card_pos_iff.mpr ⟨j⟩)
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  rw [Fintype.card_sum, Fintype.card_subtype_compl, hs,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_range r]
  have hle : Fintype.card P ≤ Fintype.card I := Fintype.card_le_of_injective r r.injective
  have hrewrite : Fintype.card I + Fintype.card J - Fintype.card P =
      Fintype.card J + (Fintype.card I - Fintype.card P) := by omega
  rw [hrewrite, Nat.mul_add, Nat.mul_comm (Fintype.card P) (Fintype.card I - Fintype.card P)]
  omega

#print axioms normalized_pivot_parameter_count
end RectangularH3.ThirdG9
