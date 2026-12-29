import Bound862
import Atlas863
import Cap864
namespace RectangularH3.Upper.Ridge
open Move Link CrossRange Backwards107 Backwards107.YearEnd Fine
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 146000
variable {a b c:ℕ}

def strip865 (a b c:ℕ) : Prop :=
  L a b<Mini.Flight.first ((deficit a b c+72)/L a b)

theorem outside865 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:8*L a b<deficit a b c) (long:¬strip865 a b c) :
    GridSpan a b c (expected a b c) := by
  by_contra bad
  exact long (small862 Mini.Flight.book863 st ha edge big bad)
theorem long865 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:8*L a b<deficit a b c) (long:137≤L a b) :
    GridSpan a b c (expected a b c) := by
  apply outside865 st ha edge big
  unfold strip865 Mini.Flight.first
  split_ifs <;> omega

def box865 (a b c:ℕ) : Prop :=
  L a b≤136 ∧ a≤69 ∧ b≤90 ∧ c≤318 ∧
    2*L a b<c+54 ∧ 8*L a b<deficit a b c ∧ deficit a b c+72<12*L a b ∧ strip865 a b c

theorem bound865 (st:Strict a b c) (ha:48≤a) (edge:L a b+5≤c)
    (big:8*L a b<deficit a b c) (bad:¬GridSpan a b c (expected a b c)) :
    box865 a b c := by
  have short:=small862 Mini.Flight.book863 st ha edge big bad
  have hi:deficit a b c+72<12*L a b:=by
    by_contra! g
    exact bad (high854 st ha edge g)
  have cc:2*L a b<c+54:=by
    by_contra! g
    exact bad (lower757 ha st.ordered₁ edge g)
  have ll:L a b+2=a+b:=by unfold L;omega
  have eq:expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have price:c*deficit a b c≤expected a b c*L a b:=by
    have w:=(rawVolume (by omega) st.ordered₁ (show L a b≤c by omega)).1
    nlinarith only [w,congrArg (fun u=>u*c) eq]
  obtain ⟨lt,aa,bb,ct⟩:=cap864 ha st.ordered₁ ll eq price big hi short
  exact ⟨lt,aa,bb,ct,cc,big,hi,short⟩
def final865 (P:Scope) : Scope := fun a b c=>P a b c ∧ box865 a b c
theorem reduced865 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final865 P) := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have big:8*L a b<deficit a b c:=by
    by_contra! small
    exact bad (official731 P st ⟨⟨p.1,small⟩,p.2⟩ lo gap ha nh hard)
  exact bad (w st ⟨⟨p.1,bound865 st ha lo big bad⟩,p.2⟩ lo gap ha nh hard)
theorem official865 : RootPortFourth198 (fun a b c=>¬box865 a b c) := by
  apply (reduced865 _).mpr
  intro a b c _ p
  exact (p.1.1 p.1.2).elim
#print axioms outside865
#print axioms long865
#print axioms bound865
#print axioms reduced865
#print axioms official865
theorem combine865 {P:Scope} {second fa fb fc : Prop}
    (old : (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 P ∧ fa ∧ fb ∧ fc) :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔
      second ∧ RootPortFourth198 (final865 P) ∧ fa ∧ fb ∧ fc :=
  old.trans (and_congr Iff.rfl (and_congr (reduced865 _) Iff.rfl))
#print axioms combine865
end RectangularH3.Upper.Ridge
