import List902
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 160000
def final903 (P:Scope) : Scope := fun a b c=>P a b c ∧ (a,b,c)∈list902
theorem reduced903 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final903 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have m:=missing894 tables894 st p.2 lo gap ha nh hard bad
  exact bad (w st ⟨⟨p.1,keep902 m bad⟩,p.2⟩ lo gap ha nh hard)
theorem official903 : RootPortFourth198 (fun a b c=>(a,b,c)∉list902) := by
  apply (reduced903 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
theorem outside903 : RootPortFourth198 (fun a b c=>58≤a ∨ 68≤b ∨ 237≤c ∨ 115≤L a b) := by
  apply (reduced903 _).mpr
  intro a b c _ p
  obtain ⟨_,_,_,_,h,i,j,k,_⟩:=bounds902 p.1.2
  have := p.1.1
  change 58≤a ∨ 68≤b ∨ 237≤c ∨ 115≤L a b at this
  omega

def remaining903 : Prop := ∀ a b c:ℕ, (a,b,c)∈list902 → GridSpan a b c (expected a b c)
theorem fourth903 (w:remaining903) (P:Scope) : RootPortFourth198 P := by
  apply (reduced903 _).mpr
  intro a b c _ p _ _ _ _ _
  exact w a b c p.1.2

theorem combine903 {P:Scope} {second fa fb fc : Prop}
    (old : (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ remaining903 ∧ fa ∧ fb ∧ fc := by
  constructor
  · intro h
    obtain ⟨two,_,tail⟩:=old.mp h
    refine ⟨two,?_,tail⟩
    intro a b c mem
    obtain ⟨ha,ab,bc,ub,_⟩:=bounds902 mem
    exact h a b c (by omega) ab bc ub
  rintro ⟨two,w,tail⟩
  exact old.mpr ⟨two,fourth903 w P,tail⟩
#print axioms reduced903
#print axioms official903
#print axioms outside903
#print axioms fourth903
#print axioms combine903
end RectangularH3.Upper.Ridge
