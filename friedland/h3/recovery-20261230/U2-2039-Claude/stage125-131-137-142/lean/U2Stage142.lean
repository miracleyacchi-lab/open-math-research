import U2Stage125
import U2Bare141
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}
open Num120

def band142 (a b c:ℕ):Prop:=
  ∃m d H:ℕ,Strip137 a b c (expected a b c) m d H ∧
    c*deficit a b c+a*(d+1)≤expected a b c*L a b

theorem grid142 (st:Strict a b c) (p:P a b c) (h:band142 a b c):
    GridSpan a b c (expected a b c):=by
  obtain ⟨m,d,H,s0,vol⟩:=h
  have a4:=st.first
  have ab:=st.ordered₁
  obtain ⟨_,eq,_,_,_⟩:=facts p
  obtain ⟨u,ok⟩:=s0.paper vol (volume st eq).1 (by unfold L;omega)
  exact verify123 ok

theorem closed142 : secondPort1113 (onBand (after1267 S) band142):=by
  intro a b c st h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact grid142 st h.1.1 h.1.2

theorem del142 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔
    secondPort1113 (onBand base (fun a b c=>B a b c ∧ ¬band142 a b c)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:band142 a b c
  · exact closed142 st ⟨⟨project g.1.1,ok⟩,g.2⟩
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

def rest142 (a b c:ℕ):Prop:=rest131 a b c ∧ ¬band142 a b c
def finite142 (a b c:ℕ):Prop:=finite131 a b c ∧ ¬band142 a b c

theorem target142 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base rest142) ∧ secondPort1113 (onBand base finite142):=
  target131.trans (and_congr (del142 rest131) (del142 finite131))

#check closed142
#print axioms closed142
#check target142
#print axioms target142
end
end RectangularH3.U2Jan
