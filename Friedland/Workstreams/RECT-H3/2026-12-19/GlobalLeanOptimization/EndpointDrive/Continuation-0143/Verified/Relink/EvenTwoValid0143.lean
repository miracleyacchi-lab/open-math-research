import ThirdOfficialAfterRestored387Ends
import EvenTwoAlternating0058
import EvenTwoRankGate0143

namespace RectangularH3.Backwards107

def evenOwnerTwoAltHit0143 : Scope := fun a b c =>
  ∃ h m : ℕ, 2≤h ∧ 7≤m ∧ a=2*h ∧ b=2*m ∧ c=2*m+2*h ∧ (2*h-1)*(2*h-2)<4*m

theorem valid_even_owner_two_alt0143 : Valid evenOwnerTwoAltHit0143 := by
  rintro a b c hs ⟨h,m,hh,hm,rfl,rfl,rfl,hr⟩
  change GridSpan (2*h) (2*m) (2*m+2*h) (expected (2*h) (2*m) (2*m+2*h))
  rw [(even_owner_two_rank_gate0143 hh hm hs.ordered₁).mpr hr]
  exact EarlyTransport46.grid_even_owner_two_alt0058 hh hm

#print axioms valid_even_owner_two_alt0143
end RectangularH3.Backwards107
