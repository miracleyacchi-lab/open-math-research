import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY bounded-cost positive former hard-key witness selector.
    Each proposed t,u is independently checked in the complete literal
    original inequality (Nat arithmetic). False means unresolved, not
    a proof of original hard membership. No candidate table or scan. -/
namespace RectangularH3.DotFiniteCoverage2039.FormerHardNumeric

def slots (a c r : Nat) : Nat := min a (r/(c/2))

-- Original ShortPencil.Wide.Gate uses slots a c r exactly.
def wide (a b c r : Nat) : Bool :=
  decide (a≤b ∧ 2≤c ∧ c%2=0 ∧ 3≤slots a c r ∧
    2*(a*b)≤2*r+slots a c r*LNumeric2039 a b)

-- Original OddGate2320, taking actual candidate witnesses t,u.
def oddPay (a b c r t u : Nat) : Bool :=
  decide (a≤b ∧ c%2=1 ∧
    3≤t ∧ t%2=1 ∧ t≤a ∧ c/2*t+u≤r ∧
    2*(a*b)≤2*r+t*LNumeric2039 a b ∧ u≤a ∧
    (a-u)*(b-u)≤r-u)

-- Original MixedThreeGate2342, taking actual candidate witnesses t,u.
def mixedPay (a b c r t u : Nat) : Bool :=
  decide (a≤b ∧ 3≤c ∧ c%2=1 ∧
    3≤t ∧ t%2=1 ∧ t≤a ∧ (c-3)/2*t+3*u≤r ∧
    2*(a*b)≤2*r+t*LNumeric2039 a b ∧ 2*u≤a ∧
    a*b≤r+u*LNumeric2039 a b)

/-- One deterministic candidate for odd t. Its optimality is NOT used
    in the proof: the complete actual literal inequalities are tested. -/
def proposedT (a b r : Nat) : Nat :=
  let l:=LNumeric2039 a b
  let t:=max 3 ((2*(a*b-r)+l-1)/l)
  t+(t+1)%2

def proposedOddU (a c r t : Nat) : Nat := min a (r-c/2*t)

def proposedMixedU (a b r : Nat) : Nat :=
  (a*b-r+LNumeric2039 a b-1)/LNumeric2039 a b

/-- Positive old pencil witness, constant number of integer checks;
    no traversal of bounded t/u and no old negative inference. -/
def pencilHit (a b c r : Nat) : Bool :=
  let t:=proposedT a b r
  wide a b c r ||
    (oddPay a b c r t (proposedOddU a c r t) ||
      mixedPay a b c r t (proposedMixedU a b r))

/-- Exactly the three axis permutations in CurrentP71.hard, with the
    same original r. Modulo tests use actual E=ab-r, transported only by
    the literal window rank identity. -/
def hit2039 (x : RankRow2039) : Bool :=
  let a:=x.a
  let b:=x.b
  let r:=x.r
  let c:=rankHighNumeric2039 a b r
  let e:=a*b-r
  decide (e%a=0 ∨ e%b=0) ||
    (pencilHit a b c r || (pencilHit a c b r || pencilHit b c a r))

end RectangularH3.DotFiniteCoverage2039.FormerHardNumeric
