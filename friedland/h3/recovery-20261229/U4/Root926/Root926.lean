import List925
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 160000
def final926 (P:Scope) : Scope := fun a b c=>P a b c ∧ (a,b,c)∈list925
theorem reduced926 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final926 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have m:=missing894 tables894 st p.2 lo gap ha nh hard bad
  exact bad (w st ⟨⟨p.1,keep925 (keep910 (keep902 m bad) bad) bad⟩,p.2⟩ lo gap ha nh hard)
theorem official926 : RootPortFourth198 (fun a b c=>(a,b,c)∉list925) := by
  apply (reduced926 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
theorem outside926 : RootPortFourth198 (fun a b c=>54≤a ∨ 58≤b ∨ c≤208 ∨ 211≤c ∨ L a b%2=0) := by
  apply (reduced926 _).mpr
  intro a b c _ p
  obtain ⟨h,i,j,k,l⟩:=bounds925 p.1.2
  have := p.1.1
  change 54≤a ∨ 58≤b ∨ c≤208 ∨ 211≤c ∨ L a b%2=0 at this
  omega

def remaining926 : Prop := GridSpan 48 53 210 1729 ∧ GridSpan 50 57 209 1897 ∧
  GridSpan 51 56 209 1901 ∧ GridSpan 53 54 209 1905

theorem exact926 : remaining911 ↔ remaining926 := by
  constructor
  · intro h
    exact ⟨h 48 53 210 (by decide +kernel),h 50 57 209 (by decide +kernel),
      h 51 56 209 (by decide +kernel),h 53 54 209 (by decide +kernel)⟩
  rintro ⟨f,g,h,i⟩ a b c mem
  by_contra bad
  have k:=keep925 mem bad
  simp only [list925,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact bad f
  · exact bad g
  · exact bad h
  exact bad i

theorem fourth926 (w:remaining926) (P:Scope) : RootPortFourth198 P := fourth911 (exact926.mpr w) P

theorem combine926 {P:Scope} {second fa fb fc : Prop}
    (old : (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ remaining926 ∧ fa ∧ fb ∧ fc  :=
  (combine911 old).trans (and_congr Iff.rfl (and_congr exact926 Iff.rfl))
#print axioms exact926
#print axioms reduced926
#print axioms official926
#print axioms outside926
#print axioms fourth926
#print axioms combine926
end RectangularH3.Upper.Ridge
