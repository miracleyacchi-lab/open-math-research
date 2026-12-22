import StarGapEvenExit0615
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveGapTwoEvenHit0615 (a b c : ℕ) : Prop :=
  ∃ m : ℕ, 5≤m ∧ a=5 ∧ b=2*m ∧ c=2*m+2

theorem valid_five_gap_two_even0615 : Valid fiveGapTwoEvenHit0615 := by
  rintro a b c hs ⟨m,hm,rfl,rfl,rfl⟩
  exact StarBlocks0338.gap_two_even_grid0615 hm

#print axioms valid_five_gap_two_even0615
end RectangularH3.Backwards107
