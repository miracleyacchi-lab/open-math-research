import Plateau813
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

def final816 (P:Scope):Scope :=
  fun a b c => final800 P a b c ∧ deficit a b c+72<16*L a b

theorem reduced816 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final816 P) := by
  refine (reduced800 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have band:=p.1.2.2.2.2.2.2.1
  exact bad (w st ⟨⟨p.1,bound813 st ha lo band bad⟩,p.2⟩ lo gap ha nh hard)

theorem high816 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:16*L a b≤deficit a b c+72) : GridSpan a b c (expected a b c) := by
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  rcases le_or_gt (23*L a b) (deficit a b c+60) with g|g
  · exact through771 st ha edge g
  rcases le_or_gt (c+54) (2*L a b) with h|h
  · exact lower757 ha ab edge h
  by_contra bad
  exact not_lt.mpr big (bound813 st ha edge ⟨h,by omega,g⟩ bad)
theorem official816 : RootPortFourth198 (fun a b c=>16*L a b≤deficit a b c+72) := by
  intro a b c st p lo _ ha
  exact fun _ _ => high816 st ha lo p.1
#print axioms reduced816
#print axioms high816
#print axioms official816
end RectangularH3.Upper.Ridge
