import ThirdFourGrid103
namespace RectangularH3.Backwards107
open scoped Nat
theorem third_direct_four_actual_grid_next {a b c : ℕ}
    (h : c=a+b+1 ∧ 6≤a ∧ 17≤b ∧ expected a b c=(a*(2*b+3))⌈/⌉4) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,ha,hb,he⟩
  exact EarlyTransport46.third_gap_direct_four_grid103 ha hb he
#print axioms third_direct_four_actual_grid_next
end RectangularH3.Backwards107
