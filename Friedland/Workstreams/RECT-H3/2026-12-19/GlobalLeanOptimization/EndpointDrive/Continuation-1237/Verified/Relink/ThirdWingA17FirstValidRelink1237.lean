import P38ScopeInterfaceRelink1237
import ThirdWingThinA17Part00Relink1237

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdWingA17FirstHit0910 : Scope := fun a b c =>
  a = 17 ∧ (b = 28 ∨ b = 32 ∨ b = 34) ∧ c = a+b+1

theorem valid_third_wing_a17_first_0910 : Valid thirdWingA17FirstHit0910 := by
  intro a b c _ h
  rcases h with ⟨rfl, h | h | h, rfl⟩
  · subst b
    exact wing_thin_17_28_actual
  · subst b
    exact wing_thin_17_32_actual
  · subst b
    exact wing_thin_17_34_actual

end RectangularH3.Backwards107
