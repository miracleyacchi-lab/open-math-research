import List910
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 160000
def final911 (P:Scope) : Scope := fun a b c=>P a b c ∧ (a,b,c)∈list910
theorem reduced911 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final911 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have m:=missing894 tables894 st p.2 lo gap ha nh hard bad
  exact bad (w st ⟨⟨p.1,keep910 (keep902 m bad) bad⟩,p.2⟩ lo gap ha nh hard)
theorem official911 : RootPortFourth198 (fun a b c=>(a,b,c)∉list910) := by
  apply (reduced911 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
theorem outside911 : RootPortFourth198 (fun a b c=>56≤a ∨ 61≤b ∨ 224≤c ∨ 109≤L a b ∨ 10*L a b≤deficit a b c+72) := by
  apply (reduced911 _).mpr
  intro a b c _ p
  obtain ⟨h,i,j,k,_⟩:=bounds910 p.1.2
  have := p.1.1
  change 56≤a ∨ 61≤b ∨ 224≤c ∨ 109≤L a b ∨ 10*L a b≤deficit a b c+72 at this
  omega

def remaining911 : Prop := ∀ a b c:ℕ, (a,b,c)∈list910 → GridSpan a b c (expected a b c)
theorem fourth911 (w:remaining911) (P:Scope) : RootPortFourth198 P := by
  apply (reduced911 _).mpr
  intro a b c _ p _ _ _ _ _
  exact w a b c p.1.2

theorem combine911 {P:Scope} {second fa fb fc : Prop}
    (old : (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ remaining911 ∧ fa ∧ fb ∧ fc := by
  constructor
  · intro h
    obtain ⟨two,_,tail⟩:=old.mp h
    refine ⟨two,?_,tail⟩
    intro a b c mem
    obtain ⟨ha,ab,bc,ub,_⟩:=bounds902 (old910 mem)
    exact h a b c (by omega) ab bc ub
  rintro ⟨two,w,tail⟩
  exact old.mpr ⟨two,fourth911 w P,tail⟩
#print axioms reduced911
#print axioms official911
#print axioms outside911
#print axioms fourth911
#print axioms combine911
end RectangularH3.Upper.Ridge
