import Mathlib

namespace ResearchVerification.Friedland.ExtraArmPencil

/-- One backward step in the leading-coefficient filtration of a linear pencil.
The sign can be absorbed in the witness when the set is a submodule. -/
def pencilStep {R V W : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (A B : V →ₗ[R] W) (S : Set V) : Set V :=
  {u | ∃ v ∈ S, A v = B u}

theorem pencilStep_mono {R V W : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (A B : V →ₗ[R] W) : Monotone (pencilStep A B) := by
  intro S T h u hu
  rcases hu with ⟨v, hv, he⟩
  exact ⟨v, h hv, he⟩

/-- Arithmetic consequence of a lower bound on the lost dimension. -/
theorem block_cut_from_loss (n budget requested capacity : ℤ)
    (h : n ≤ budget - (requested - capacity)) :
    requested ≤ capacity + (budget - n) := by omega

/-- For the 6 x 6 x 8 perfect selected cyclic system, a repeated opposite
pair has a deficit of four in its two-coordinate block. -/
theorem opposite_pair_deficit :
    (4 : ℤ) * 2 + 2 * (6 + 8 - 2) -
      2 * ((6 - 2) * (8 - 2 - 2) - (2 - 1) * 2) = 4 := by norm_num

end ResearchVerification.Friedland.ExtraArmPencil

#print axioms ResearchVerification.Friedland.ExtraArmPencil.pencilStep_mono
#print axioms ResearchVerification.Friedland.ExtraArmPencil.block_cut_from_loss
#print axioms ResearchVerification.Friedland.ExtraArmPencil.opposite_pair_deficit
