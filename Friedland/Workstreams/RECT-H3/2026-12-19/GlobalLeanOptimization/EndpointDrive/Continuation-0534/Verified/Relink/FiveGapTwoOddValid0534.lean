import StarGapTwoExit0534
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveGapTwoOddHit0534 (a b c : ℕ) : Prop :=
  ∃ m : ℕ, 2≤m ∧ a=5 ∧ b=2*m+1 ∧ c=2*m+3

theorem valid_five_gap_two_odd0534 : Valid fiveGapTwoOddHit0534 := by
  rintro a b c hs ⟨m,hm,rfl,rfl,rfl⟩
  exact StarBlocks0338.gap_two_odd_grid hm

#print axioms valid_five_gap_two_odd0534
end RectangularH3.Backwards107
