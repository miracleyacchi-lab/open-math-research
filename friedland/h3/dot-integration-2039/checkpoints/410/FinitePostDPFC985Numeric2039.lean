import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY exact arithmetic source copy from FC954.lean. All helpers
    must compare to their actual selected FCCheck counterparts by kernel.
    Search merely proposes a positive old paid985 witness at x=y=E. -/
namespace RectangularH3.DotFiniteCoverage2039.FC985Numeric
def V (a j d q : Nat) := min (a-d) (a-(1+(j+1-q)*(d-1)))
def P (a j d q : Nat) := min (V a j d q) (min q j)
def U (a j d q : Nat) := min (V a j d q) (a-(j+1))
def H (a j d q : Nat) := min (V a j d q) (P a j d q+U a j d q)
def after (d x y : Nat) (f : Nat → Nat) := x*f d + y*f (d-1)
def feas (a b E j : Nat) : Bool :=
  let d := (E+j)/b+1
  let x := (E+j)%b
  let y := b-(x+1)
  let need := j*d*(a-(j+1))
  decide (2≤d ∧ d≤a ∧
    1+(j+1-d)*(d-1)≤a ∧
    (0<y → 1+(j+1-(d-1))*(d-1)≤a) ∧
    j*j≤after d x y (P a j d) ∧
    need≤after d x y (U a j d) ∧
    j*j+need≤after d x y (H a j d))

def fan (a b x j : Nat) : Bool :=
  let d:=(x+j)/b+1
  let n:=b-1
  let m:=a-(j+1)
  let p:=(j*j+n-1)/n
  let N:=x+(j+1)-d-n*j
  let z:=N/m
  let D:=(z+1)*m-N
  let v:=n*(d-(j+1))+j*j
  decide (j+1≤d ∧ j*j≤n*p ∧
    ((p≤j ∧ d-j+(d-(j+1)+p)≤m ∧ v≤m*(n-((d-1)*(j-z)+j)) ∧ (d-1)*(j-z)+j≤n) ∨
     (p+1≤j ∧ D≤n ∧ d-j+1+(d-(j+1)+p+(d-1))≤m ∧
      v+(d-1)*D≤m*(n-((d-1)*(j-(z+1))+j)) ∧ (d-1)*(j-(z+1))+j≤n)))

def bill (a b x y j : Nat) : Bool :=
  let l:=a+b-2
  let u:=a*b*l/(y+1)+1-l
  decide (2≤j ∧ j+1<a ∧ (x+j)/b=(y+j)/b ∧ 10*j+15≤2*l ∧
    y+(j+2)≤a*b-y ∧ y≤(j+1)*(l-j) ∧ l*l≤(j*l-y)*(u-l) ∧
    l*l≤(x-l)*(u-l) ∧ 2*(y*y)≤(j+1)*(y-l)*(2*l-(2*j+3)) ∧
    (5*y-25*l)*(y*(2*j-1))+32*(x*l)*l≤32*(u*(x-l))*l)


/-- A bounded original old witness search. We only try x=y=E; omitted
    interval witnesses and the independent Bank89 alternative stay open. -/
def hit2039 (x : RankRow2039) : Bool :=
  let a := x.a
  let b := x.b
  let r := x.r
  let E := a*b-r
  decide (7≤a ∧ LNumeric2039 a b+5≤rankHighNumeric2039 a b r ∧ 2*LNumeric2039 a b≤E) &&
    (List.range a).any (fun j => bill a b E E j && (feas a b E j || fan a b E j))

end RectangularH3.DotFiniteCoverage2039.FC985Numeric
