import FinitePostDPScanVNumeric2039

/-! SOURCE-ONLY exact scalar bank checks copied from the original V24 files.
    No proof by the JS roster, no new geometric paid cut. The actual
    equality bridge and Four's original scanV equality MUST pass strict/K
    before any check is consumed. -/
namespace RectangularH3.DotFiniteCoverage2039.FormerBankNumeric

-- Actual683 / Bank29.after. This expression is checked against the actual
-- selected definition rather than assumed from the similarly named Paper89.
def after (d x y : Nat) (f : Nat → Nat) := x*f d+y*f (d-1)
def R101 (a j d q : Nat) : Nat := a-d-(j-q)*(d-1)
def B101 (a j d q : Nat) : Nat := min (R101 a j d q-(a-(j+1))) (min q j)

-- V24First1125.lean check101, including literal short-column implication.
def check101 (a b e j : Nat) : Bool :=
  let d:=(e+j)/b+1
  let x:=(e+j)%b
  let y:=b-(x+1)
  let A:=after d x y (fun q=>min (R101 a j d q) (min q j))
  let u:=after d x y (fun q=>min (R101 a j d q) (a-(j+1)))
  let z:=after d x y (B101 a j d)
  decide (2≤d ∧ d+(j-d)*(d-1)≤a ∧ (0<y → d+(j-(d-1))*(d-1)≤a) ∧
     j*j≤A ∧ j*d*(a-(j+1))+(j*j-z)≤u)

-- V24Tests1124.lean check103; all subtractions/divisions are Nat.
def check103 (a b e j : Nat) : Bool :=
  let d:=(e+j)/b+1
  let m:=a-(j+1)
  let v:=d-j
  let n:=b-1
  let p:=(j*j+n-1)/n
  let T:=min m (a-d-p)
  let N:=e+j+1-d-n*j
  let z:=N/m
  decide (j+1≤d ∧ v<m ∧ p≤j ∧ v≤T ∧
    (j*m≤N ∨ d*(j-z)*(m-v)≤(n-z)*(T-v)))

-- Wide1151.lean acceptsV; do NOT substitute Hall's sufficient a<256 gate.
-- The rank and E are valid at cHigh only after the original window proof.
def acceptsV (a b c r j t : Nat) : Bool :=
  let l:=LNumeric2039 a b
  let e:=a*b-r
  decide (7≤a ∧ a≤b ∧ l+5≤c ∧ l≤e ∧ 2≤j ∧ j+1<a ∧ 2*(j+1)-3+j≤l ∧ e+(j+2)≤r ∧
    e≤(j+1)*(l-(j+1)+1) ∧ t≤j ∧ e≤(t+1)*(l-(t+1)+1)) &&
    (check101 a b e j || check103 a b e j) && WideV24Numeric.scanV l e c r j t

def acceptsVRow2039 (x : RankRow2039) : Bool :=
  (List.range x.a).any fun j =>
    (List.range (j+1)).any fun t =>
      acceptsV x.a x.b (rankHighNumeric2039 x.a x.b x.r) x.r j t

-- V24Grid1126.lean: exact numeric conditions AND actual mark check only.
-- The scan705 condition is NOT elided and NOT replaced by scanV.
def at1126MarkNumeric2039 (a b c r j : Nat) : Bool :=
  let l:=LNumeric2039 a b
  let e:=a*b-r
  decide (7≤a ∧ a≤b ∧ l+5≤c ∧ 2*l≤e ∧ 2≤j ∧ j+1<a ∧ 2*(j+1)-3+j≤l ∧ e+(j+2)≤r ∧
    e≤(j+1)*(l-(j+1)+1) ∧ e≤j*l ∧ e*e≤(j+1)*l*(e-l) ∧
    l*l≤(j*l-e)*(c-l) ∧ l*l≤(e-l)*(c-l)) &&
    (check101 a b e j || check103 a b e j)

/-- Parametric executable screen. Caller must later show equality or
    one-sided soundness to the true scan705; no failure is exclusion. -/
def at1126Row2039 (scan : Nat → Nat → Nat → Nat → Nat → Bool) (x : RankRow2039) : Bool :=
  (List.range x.a).any fun j =>
    at1126MarkNumeric2039 x.a x.b (rankHighNumeric2039 x.a x.b x.r) x.r j &&
    scan (LNumeric2039 x.a x.b) (x.a*x.b-x.r) (rankHighNumeric2039 x.a x.b x.r) x.r j

end RectangularH3.DotFiniteCoverage2039.FormerBankNumeric
