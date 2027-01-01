import U2Stage112
import U2All118
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}

abbrev Numerics119 (a b c r:ℕ):=
  Plans118 (@prev59 a) next59 (shared59 b r) (spare59 b r) (K63 b r) (ell63 c r)
def Ready119 (a b c r:ℕ):Prop:=∃u:Numerics119 a b c r,pays118 u

theorem works119 (ha:3≤a) (num:Ready119 a b c r):Works112 a b c r:=by
  obtain ⟨u,hu⟩:=num
  exact sites118 u (fun i=>(cycle59 ha i).2.2.1) (fun i=>(cycle59 ha i).1)
    (fun i=>(cycle59 ha i).2.1) hu

theorem grid119 (ha:3≤a) (hc:0<c) (lo:a*b≤2*r) (up:3*r≤a*(2*b))
    (ac:2*r≤a*c) (h:Ready119 a b c r):GridSpan a b c r:=
  span112 ha hc lo up ac (works119 ha h)

theorem central119 (st:Strict a b c) (h:base a b c) (cent:large71 a b c)
    (num:Ready119 a b c (expected a b c)):GridSpan a b c (expected a b c):=by
  obtain ⟨ha,hc,lo,up⟩:=scale60 st h cent.1
  have edge:L a b+5≤c:=cent.1.1.1.1.2.2.2.1
  exact grid119 ha hc lo up (half64 st h (by omega)) num

#print axioms grid119
#print axioms central119
end
end RectangularH3.U2Jan
