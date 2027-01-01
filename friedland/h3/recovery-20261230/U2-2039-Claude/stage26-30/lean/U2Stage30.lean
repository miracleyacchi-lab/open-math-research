import U2Stage29
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 55000
variable {a b c r d e l m : ℕ}

/-- Six possible deficits for a fixed d. This uses equations instead of
    truncated subtraction, so endpoint conventions are unambiguous. -/
def six30 (e d : ℕ) : Prop :=
  e+1=d*d ∨ e+2=d*d ∨ e+d+2=d*d ∨ e+d+1=d*d ∨ e+d=d*d ∨ e+d=d*d+1

theorem positions30 (hm:27≤m) (md:m*d≤e) (ub:e<(m+1)*d)
    (lo:m+1≤d) (hi:d≤m+2) (away:¬six30 e d) :
    e+3≤(m+1)*d ∧ m*m+m+2≤e := by
  unfold six30 at away
  rcases (show d=m+1 ∨ d=m+2 by omega) with rfl|rfl
  · have t : m*(m+1)=m*m+m:=by ring
    have v : (m+1)*(m+1)=m*(m+1)+(m+1):=by ring
    omega
  have t : m*(m+2)=m*m+2*m:=by ring
  have v : (m+2)*(m+2)=(m+1)*(m+2)+(m+2):=by ring
  omega

theorem gridExceptSix30 (st:Strict a b c) (edge:L a b+5≤c)
    (big:2*b<3*a) (hb:501≤b) (eq:deficit a b c=L a b+d) (sm:15*d<L a b)
    (sq:deficit a b c<d*d) (away:¬six30 (deficit a b c) d) :
    GridSpan a b c (expected a b c) := by
  let m:=deficit a b c/d
  have ll:L a b+2=a+b:=by unfold L;omega
  have dp:0<d:=by by_contra! zero;rw [show d=0 by omega] at sq;omega
  have md:m*d≤deficit a b c:=Nat.div_mul_le_self _ _
  have ub:deficit a b c<(m+1)*d:=(Nat.div_lt_iff_lt_mul dp).mp (by unfold m;omega)
  have grow:m+1≤d:=(Nat.div_lt_iff_lt_mul dp).mpr sq
  by_cases far:m+7≤d
  · exact gridMarked st hb big eq sm far
  have hm:27≤m:=by
    by_contra! bad
    have cap:=Nat.mul_le_mul (show m≤26 by omega) (show d≤32 by omega)
    rw [add_mul,one_mul] at ub
    omega
  by_cases step:m+3≤d
  · exact cycleGrid27 st edge big hb eq sm hm md ub (by omega) (.inl step)
  obtain ⟨gap,rank⟩:=positions30 hm md ub grow (by omega) away
  exact cycleGrid29 st edge big hb eq sm hm md gap grow (by omega) rank

#print axioms positions30
#print axioms gridExceptSix30

def finite30 (a b c:ℕ) : Prop :=
  let e:=deficit a b c
  let d:=e-L a b
  finite22 a b c ∧
    (501≤b → 12≤a ∧ 30≤d ∧ d≤84 ∧ b-a≤251 ∧ e/d<d ∧ d≤e/d+2 ∧ six30 e d)

theorem reduce30 (st:Strict a b c) (edge:L a b+5≤c) (h:base a b c)
    (old:finite22 a b c) (bad:¬GridSpan a b c (expected a b c)) :
    finite30 a b c := by
  refine ⟨old,?_⟩
  intro hb
  have ha:12≤a:=by have := old.1.2.1;omega
  have diag:newDiagonal a b c:=by
    rcases old.1.1.1.2 with s|u|v
    · unfold short at s;omega
    · have :=u.1;omega
    exact v
  have main:=diag.1.2.2.2.2.2.2.2
  rcases main with low|⟨_,hi,big,sm,mlo,_⟩
  · omega
  let e:=deficit a b c
  let d:=e-L a b
  have hd:30≤d:=diag.2.2.1 hb
  have approx:d≤86:=diag.2.1
  obtain ⟨_,eq,sq,_,_⟩:=facts (project h)
  have six:six30 e d:=by
    by_contra away
    exact bad (gridExceptSix30 st edge big hb eq sm sq away)
  have bound:d*d≤e+d+2:=by unfold six30 at six;omega
  have rat : d≤e/d+2 := by
    have t : (d-2)*d≤e := by
      rw [Nat.sub_mul];omega
    have :=(Nat.le_div_iff_mul_le (show 0<d by omega)).mpr t
    omega
  have cap:d≤84:=by
    have ab:=st.ordered₁
    have ll:L a b+2=a+b:=by unfold L;omega
    have le:e=L a b+d:=eq
    by_contra! nope
    have power:=Nat.mul_le_mul_right d (show 85≤d by omega)
    omega
  have width:b-a<3*d:=(old.2 ha (by omega)).2.1
  exact ⟨ha,hd,cap,by omega,mlo,rat,six⟩

theorem finite_iff30 :
    secondPort1113 (onBand base finite22) ↔ secondPort1113 (onBand base finite30) := by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases grid:GridSpan a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  exact h st ⟨⟨g.1.1,reduce30 st edge g.1.1 g.1.2 grid⟩,g.2⟩ cap edge

theorem target30 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite30) :=
  target24.trans (and_congr Iff.rfl finite_iff30)

#print axioms reduce30
#print axioms finite_iff30
#check target30
#print axioms target30
end RectangularH3.U2Jan
