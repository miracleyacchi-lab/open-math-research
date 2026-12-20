import ActualNarrowChild
import ThirdCombinedNext
import ThirdFiniteAllocationGridAcceptedBNext
import ThirdNegativeFourNext

namespace RectangularH3.EarlyTransport46

def ThirdNegativeFourHitNext (a b : ℕ) : Prop :=
  (a=13 ∧ b=27) ∨ (a=14 ∧ b=49) ∨ (a=15 ∧ b=31) ∨ (a=18 ∧ b=37)

theorem third_negative_four_hit_grid_next {a b : ℕ} (h : ThirdNegativeFourHitNext a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact third_grid_13_27_41_next
  · exact third_grid_14_49_64_next
  · exact third_grid_15_31_47_next
  · exact third_grid_18_37_56_next

def ThirdAfterAcceptedNext (a b : ℕ) : Prop :=
  (∃ s, ThirdThinRemainNext a b s) ∨
  ((∃ s, ThirdNegativeRemainNext a b s) ∧ ¬ThirdNegativeFourHitNext a b ∧
    ¬ (∃ p ∈ thirdAllocationPacksAcceptedBNext, p.hit a b))

theorem third_after_accepted_next {a b : ℕ} (ha : 4≤a) (hab : a≤b)
    (rest : ThirdAfterAcceptedNext a b → GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  apply third_gap_of_remaining_next ha hab
  · intro s hs
    exact rest (.inl ⟨s,hs⟩)
  · intro s hs
    by_cases hf : ThirdNegativeFourHitNext a b
    · exact third_negative_four_hit_grid_next hf
    by_cases hp : ∃ p ∈ thirdAllocationPacksAcceptedBNext, p.hit a b
    · exact third_finite_grid_acceptedb_next hp
    exact rest (.inr ⟨⟨s,hs⟩,hf,hp⟩)

end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107.Parametric
open EarlyTransport46

theorem exact_parent_after_checked_third_next :
    H3Exact ↔ PaperRows ThirdAfterAcceptedNext full :=
  exact_parent_iff_residual_after_narrow third_after_accepted_next

theorem reference_child_after_checked_third_next :
    Reference.H2 ↔ PaperRows ThirdAfterAcceptedNext child :=
  reference_child_iff_residual_after_narrow third_after_accepted_next

#print axioms exact_parent_after_checked_third_next
#print axioms reference_child_after_checked_third_next
end RectangularH3.Backwards107.Parametric
