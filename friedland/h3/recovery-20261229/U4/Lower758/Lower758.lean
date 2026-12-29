import Lower757

namespace RectangularH3.Upper.Ridge
open Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

def final758 (P : Scope) : Scope := fun a b c =>
  final731 P a b c ∧ finite756 a b c ∧ 2*L a b<c+54

theorem reduced758 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final758 P) := by
  refine (reduced731 P).trans ((reduced756 (final731 P)).trans ?_)
  constructor
  · exact fun w a b c st p=>w st ⟨⟨p.1.1,p.1.2.1⟩,p.2⟩
  intro w a b c st p lo gap ha nh hard
  rcases lt_or_ge (2*L a b) (c+54) with h|h
  · exact w st ⟨⟨p.1.1,p.1.2,h⟩,p.2⟩ lo gap ha nh hard
  exact lower757 ha st.ordered₁ lo h

theorem official758 : RootPortFourth198 (fun a b c =>
    c+54≤2*L a b ∨ ¬finite756 a b c ∨ deficit a b c≤8*L a b) := by
  apply (reduced758 _).mpr
  intro a b c _ p
  rcases retains731 _ p.1.1 with h|h|h
  · exact (not_le.mpr p.1.2.2 h).elim
  · exact (h p.1.2.1).elim
  exact (not_le.mpr p.1.1.2 h).elim
#print axioms official758
#print axioms reduced758
end RectangularH3.Upper.Ridge
