import StarEvenExit0411
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107

def fiveBottomEvenHit0411 (a b c : ℕ) : Prop :=
  ∃ m : ℕ, 5≤m ∧ a=5 ∧ b=2*m ∧ c=2*m+1

theorem valid_five_bottom_even0411 : Valid fiveBottomEvenHit0411 := by
  rintro a b c hs ⟨m,hm,rfl,rfl,rfl⟩
  exact StarBlocks0338.even_five_bottom_grid hm

#print axioms valid_five_bottom_even0411
end RectangularH3.Backwards107
