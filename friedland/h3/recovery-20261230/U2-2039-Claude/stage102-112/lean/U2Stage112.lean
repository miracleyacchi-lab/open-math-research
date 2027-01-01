import U2Plan111
import U2Stage101
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

abbrev Schedule112 (a b c r:ℕ):=
  Site111.Family (@prev59 a) next59 (shared59 b r) (spare59 b r)
    (K63 b r) (ell63 c r)

def Works112 (a b c r:ℕ):Prop:=
  ∃p:Schedule112 a b c r,Function.Injective (Site111.addr p)

theorem works112 {a b c r:ℕ} (h:Works112 a b c r):Design101 a b c r:=by
  obtain ⟨p,ok⟩:=h
  exact Site111.global111 p ok

theorem span112 (ha:3≤a) (hc:0<c) (lo:a*b≤2*r) (up:3*r≤a*(2*b))
    (ac:2*r≤a*c) (h:Works112 a b c r):GridSpan a b c r:=
  grid101 ha hc lo up ac (works112 h)

def rest112 (a b c:ℕ):Prop:=
  large71 a b c ∧ ¬ Works112 a b c (expected a b c)

theorem reduce112 :
    secondPort1113 (onBand base large71) ↔ secondPort1113 (onBand base rest112):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:Works112 a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact central101 st g.1.1 g.1.2 (works112 ok)
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

theorem target112 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base rest112) ∧ secondPort1113 (onBand base finite76):=
  target76.trans (and_congr reduce112 Iff.rfl)

#print axioms span112
#check target112
#print axioms target112
end
end RectangularH3.U2Jan
