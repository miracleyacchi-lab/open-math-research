import End948
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option maxRecDepth 170000

theorem fourth949 (P:Scope) : RootPortFourth198 P :=
  fourth926 four948 P

theorem U4 : RootPortFourth198 (fun _ _ _=>True) := fourth949 _

theorem dropFourth949 {P:Scope} {second fa fb fc:Prop} :
    (second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) ↔ (second ∧ fa ∧ fb ∧ fc):=
  ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,fourth949 P,h.2⟩⟩

theorem combine949 {P:Scope} {second fa fb fc:Prop}
    (old : (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ fa ∧ fb ∧ fc :=old.trans dropFourth949

#print RootPortFourth198
#check fourth949
#check U4
#print axioms fourth949
#print axioms U4
#print axioms dropFourth949
#print axioms combine949
end RectangularH3.Upper.Ridge
