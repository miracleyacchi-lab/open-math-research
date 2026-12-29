import Tables888
import Body894
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 160000

theorem tables894 : smallTables889 := ⟨Mini.Pool.eight888,Mini.Pool.rest888⟩
def final894 (P:Scope) : Scope := fun a b c=>P a b c ∧ (a,b,c)∈left893
theorem reduced894 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final894 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have m:=missing894 tables894 st p.2 lo gap ha nh hard bad
  exact bad (w st ⟨⟨p.1,m⟩,p.2⟩ lo gap ha nh hard)
theorem official894 : RootPortFourth198 (fun a b c=>(a,b,c)∉left893) := by
  apply (reduced894 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
theorem high894 : RootPortFourth198 (fun a b c=>11*L a b≤deficit a b c+72) := by
  apply (reduced894 _).mpr
  intro a b c _ p
  exact (not_lt.mpr p.1.1 (shape893 p.1.2).1).elim
#print axioms tables894
#print axioms reduced894
#print axioms official894
#print axioms high894
theorem combine894 {P:Scope} {second fa fb fc : Prop}
    (old : (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 (final894 P) ∧ fa ∧ fb ∧ fc :=
  old.trans (and_congr Iff.rfl (and_congr (reduced894 _) Iff.rfl))
#print axioms combine894
end RectangularH3.Upper.Ridge
