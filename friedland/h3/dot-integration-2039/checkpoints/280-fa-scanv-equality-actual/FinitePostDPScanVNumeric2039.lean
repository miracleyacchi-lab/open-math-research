import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY exact pure source copy of original WideV24 scanV and its four
    arithmetic helpers. Actual selected declaration kernel equality is
    mandatory before any positive check is consumed. No grid theorem here. -/
namespace RectangularH3.DotFiniteCoverage2039.WideV24Numeric

-- Original V24Table1131.lean:17.
def vertex (A B lo hi : Nat) : Nat := max lo (min hi ((A-B)/2))

-- Original Screen705.lean:13.
def charge705 (l j w : Nat) : Nat := (j+1)*(l-w-(j-((w/2)-(j+1)%2*((w/2)%2))))

-- Original Wide1147.lean:10–15, same vertex function.
def cut (e c r w B u v : Nat) : Bool :=
  let q:=r*w/c
  let x:=vertex (e+c) B u (min q v)
  let y:=vertex e B (max u (q+1)) v
  decide ((u≤min q v → (e+c)*x+B*w<1+r*w+x*x+B*x) ∧
       (max u (q+1)≤v → e*y+B*w<y*y+B*y))

-- Original Wide1151.lean:9–16, same cut and charge705 functions.
def branchV (l e c r j t w : Nat) : Bool :=
  if 2*j≤w then
    let P:=w*(e+l-w)
    cut e c r w ((j+1)*(l-w)) (max w ((1+r*w-P+(c-l-1))/(c-l)))
      (min (min e (P/l)) (w+t*(w-2)))
  else decide (w=1 ∨ w=2) || cut e c r w (charge705 l j w) w
    (if w=0 then e else min e (w+t*(w-2)))

def scanV (l e c r j t : Nat) : Bool := (List.range l).all (branchV l e c r j t)

/-- Pure sufficient arithmetic screen for the exact original Hall/Plan
    positive theorem. Here E=ab−r, c=literal cHigh; transport requires the
    actual window rank identity as well as semantic equality of scanV. -/
def hallGateNumeric2039 (x : RankRow2039) (j t : Nat) : Bool :=
  let a:=x.a
  let b:=x.b
  let r:=x.r
  let l:=LNumeric2039 a b
  let e:=a*b-r
  let c:=rankHighNumeric2039 a b r
  decide (a<256 ∧ 7≤a ∧ a≤b ∧ l+5≤c ∧ l≤e ∧ 2≤j ∧ j+1<a ∧
    2*(j+1)-3+j≤l ∧ e+(j+2)≤r ∧ e≤(j+1)*(l-(j+1)+1) ∧
    t≤j ∧ e≤(t+1)*(l-(t+1)+1)) && scanV l e c r j t

/-- Search only the original legal bounded j,t. rowsCheck is supplied by
    the independent Hall lane; this search has no negative-hit inference. -/
def hallOldCandidate2039 (rowsCheck : Nat → Nat → Nat → Nat → Bool)
    (x : RankRow2039) : Bool :=
  (List.range x.a).any fun j => rowsCheck x.a (x.b-1) (x.a*x.b-x.r) j &&
    (List.range (j+1)).any fun t => hallGateNumeric2039 x j t

end RectangularH3.DotFiniteCoverage2039.WideV24Numeric
