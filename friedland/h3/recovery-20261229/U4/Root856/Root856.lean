import Root854
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 26000000
set_option maxRecDepth 145000

def short856 (P : Scope) : Scope := fun a b c =>
  P a b c ∧ L a b≤215 ∧ a≤108 ∧ b≤169 ∧ c≤1256 ∧
    2*L a b<c+54 ∧ 8*L a b<deficit a b c ∧ deficit a b c+72<12*L a b

theorem cut856 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (short856 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have big:8*L a b<deficit a b c:=by
    by_contra! small
    exact bad (official731 P st ⟨⟨p.1,small⟩,p.2⟩ lo gap ha nh hard)
  have hi:deficit a b c+72<12*L a b:=by
    by_contra! h
    exact bad (high854 st ha lo h)
  have cc:2*L a b<c+54:=by
    by_contra! h
    exact bad (lower757 ha st.ordered₁ lo h)
  obtain ⟨lt,aa,bb,ct,_⟩:=bound821 st ha lo ⟨cc,big,by omega⟩ bad
  exact bad (w st ⟨⟨p.1,lt,aa,bb,ct,cc,big,hi⟩,p.2⟩ lo gap ha nh hard)

theorem combine856 {P:Scope} {second fa fb fc : Prop}
    (old : (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 (short856 P) ∧ fa ∧ fb ∧ fc :=
  old.trans (and_congr Iff.rfl (and_congr (cut856 _) Iff.rfl))
#print axioms cut856
#print axioms combine856
end RectangularH3.Upper.Ridge
