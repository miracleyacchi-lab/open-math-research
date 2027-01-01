import U2Stage76
import U2Stage64
import U2Fit100
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

def Design101 (a b c r:ℕ):Prop:=
  ∃(lc uo vsc:Pt61 a b r→ℂ) (dst:Pt61 a b r→Fin a),
  (∀j u,j≠u→j.1=u.1→lc j≠lc u ∨ uo j≠uo u) ∧
  (∀j u,j.1=u.1→lc j=lc u→dst j=dst u) ∧
  ∀g,Local100 (K63 b r g) (ell63 c r g) next59 lc uo vsc dst g

theorem grid101 (ha:3≤a) (hc:0<c) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (ac:2*r≤a*c)
    (h:Design101 a b c r):GridSpan a b c r:=by
  obtain ⟨lc,uo,vsc,dst,dist,same,get⟩:=h
  have big:ComplexSpanD a b c (Fintype.card (Pt61 a b r)):=by
    apply send97 hc (fun i=>(cycle59 ha i).1) (fun i=>(cycle59 ha i).2.2.1)
      (fun i=>(cycle59 ha i).2.2.2.1) (fun i=>(cycle59 ha i).2.2.2.2)
      (fun i=>(sizes59 ha lo up i).2) lc uo vsc dst dist same
    intro g
    obtain ⟨dim,tot⟩:=sizes59 ha lo up g
    apply receiver100 g (cycle59 ha g).2.2.1 (K:=K63 b r g) (l:=ell63 c r g)
      _ lc uo vsc dst (fun Z hz=>Q63 ha lo up g (fit64 ha ac g) Z hz) (get g)
    unfold K63
    omega
  change ComplexSpan a b c (Fintype.card (Pt61 a b r)) at big
  rw [points61 ha lo up] at big
  exact grid_of_complex big

theorem central101 (st:Strict a b c) (h:base a b c) (central:large71 a b c)
    (plan:Design101 a b c (expected a b c)):GridSpan a b c (expected a b c):=by
  obtain ⟨ha,hc,lo,up⟩:=scale60 st h central.1
  have edge:L a b+5≤c:=central.1.1.1.1.2.2.2.1
  exact grid101 ha hc lo up (half64 st h (by omega)) plan

/-- A direct proof on the full original input after1267, with a≥38.
    No auxiliary central or finite proof is used as a parameter. -/
theorem large_dimension101 (st:Strict a b c) (h:P a b c) (ha:38≤a)
    (top:c=smallRankHigh0225 a b (expected a b c)) (cap:deficit a b c≤3*b)
    (edge:L a b+5≤c):GridSpan a b c (expected a b c):=by
  rcases reduction21 st h top cap edge with grid|⟨base',cent|fin⟩
  · exact grid
  · have t:a≤8:=cent.1.2.1
    omega
  by_cases high:97≤b
  · exact diagonal51 st base' cap (by omega) high
      ((reduceFinite st base' fin).2 (by omega) (by omega)).1
  by_cases mid:57≤b
  · exact lower56 st base' cap (by omega) mid (by omega)
  by_cases ge:44≤a
  · exact small56 st base' ge (by omega) cap
  exact pass76 st base' ha (by omega) (by omega) top cap

theorem closed38 : secondPort1113 (onBand (after1267 S) (fun a _ _=>38≤a)):=by
  intro a b c st g cap edge _ _ _ _ _ _ _ _ _ _ _ _ _
  exact large_dimension101 st g.1.1 g.1.2 g.2 cap edge

theorem from_design101
    (plans:∀ {a b c:ℕ},Strict a b c→base a b c→large71 a b c→Design101 a b c (expected a b c))
    (finite:secondPort1113 (onBand base finite76)):
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))):=by
  apply target76.mpr
  refine ⟨?_,finite⟩
  intro a b c st g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact central101 st g.1.1 g.1.2 (plans st g.1.1 g.1.2)

#print axioms grid101
#print axioms central101
#check closed38
#print axioms closed38
#check from_design101
#print axioms from_design101
end
end RectangularH3.U2Jan
