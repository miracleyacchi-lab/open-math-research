import OuterOddT4Outlet0143
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107

def outerOddT4Hit0225 : Scope := fun a b c =>
  25≤a ∧ a≤47 ∧ 400*a≤b ∧ c=L a b+4 ∧ a%2=1 ∧ b%2=1

theorem valid_outer_odd_t4_0225 : Valid outerOddT4Hit0225 := by
  intro a b c _ h
  obtain ⟨ha,ha',hb,hc,ho,ho'⟩ := h
  exact outer_odd_t4_grid0143 ha ha' hb hc ho ho'

#print axioms valid_outer_odd_t4_0225
end RectangularH3.Backwards107
