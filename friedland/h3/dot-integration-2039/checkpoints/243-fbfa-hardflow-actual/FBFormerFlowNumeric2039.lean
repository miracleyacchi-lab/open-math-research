import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY exact original Flow66 scalar definitions copied from the
    pinned raw Chart66/Slope66/Room66 and Remainder269 AST.
    No geometric Flow66 theorem or candidate roster is used. -/
namespace RectangularH3.DotFiniteCoverage2039.FormerFlowNumeric

def scale (l e k : Nat) : Nat := (l+(e-l*k)%2)/2
def light (l e k : Nat) : Nat := (e-l*k+1)/2

def room (a c r k h p : Nat) : Prop :=
  2*(k+h)+p≤a ∨ 2*r+c*(h+p)≤c*(a+1)

instance (a c r k h p : Nat) : Decidable (room a c r k h p) := by
  unfold room
  infer_instance

/-- Original quota uses Nat ceilDiv (2*r) c. The bridge must prove
    equality with this explicit Nat quotient, not just sample agreement. -/
def quota (a c r k h : Nat) : Nat :=
  min k (max (a-2*(k+h)) (a+1-(2*r+c-1)/c-h))

def Free (a b c r l e k : Nat) : Prop :=
  3≤c ∧ 2≤a ∧ a≤b ∧ 1≤k ∧ k+1<a ∧ 2*r≤c*a ∧
  a*b≤r+e ∧ c*k≤r ∧ r≤c*(k+1) ∧ e+2*k≤l*(k+1) ∧
  (e≤l*k ∨ (c*(2*k+1)≤2*r ∧ e≤l*k+2*k))

instance (a b c r l e k : Nat) : Decidable (Free a b c r l e k) := by
  unfold Free
  infer_instance

def Single (a b c r l e k p : Nat) : Prop :=
  3≤c ∧ 2≤a ∧ a≤b ∧ 1≤p ∧ p≤k ∧ room a c r k 1 p ∧
  a*b≤r+e ∧ c*k≤r ∧ r≤c*(k+1) ∧
  c*light l e k≤(r-c*k)*scale l e k ∧ k<scale l e k ∧
  2*(scale l e k-1)≤p*(p-1)

instance (a b c r l e k p : Nat) : Decidable (Single a b c r l e k p) := by
  unfold Single
  infer_instance

def Double (a b c r l e k p : Nat) : Prop :=
  3≤c ∧ 2≤a ∧ a≤b ∧ 1≤p ∧ p≤k ∧ room a c r k 2 p ∧
  a*b≤r+e ∧ c*e≤r*l ∧ e%2=(k*l)%2 ∧ c*k≤r ∧
  r≤c*(k+2) ∧ 2*l≤p*(p-1)

instance (a b c r l e k p : Nat) : Decidable (Double a b c r l e k p) := by
  unfold Double
  infer_instance

/-- Exactly six original alternatives, identical order and arithmetic.
    In particular keep e+1, q−1 branches and all Nat truncations. -/
def gate (a b c r : Nat) : Prop :=
  let e:=a*b-r
  let l:=LNumeric2039 a b
  let q:=r/c
  Free a b c r l e q ∨
  Single a b c r l e q (quota a c r q 1) ∨
  Double a b c r l e q (quota a c r q 2) ∨
  Double a b c r l e (q-1) (quota a c r (q-1) 2) ∨
  Double a b c r l (e+1) q (quota a c r q 2) ∨
  Double a b c r l (e+1) (q-1) (quota a c r (q-1) 2)

instance (a b c r : Nat) : Decidable (gate a b c r) := by
  unfold gate
  dsimp only
  infer_instance

def passes (a b c r : Nat) : Prop :=
  gate a b c r ∨ gate a c b r ∨ gate b c a r

instance (a b c r : Nat) : Decidable (passes a b c r) := by
  unfold passes
  infer_instance

def hit2039 (x : RankRow2039) : Bool :=
  decide (passes x.a x.b (rankHighNumeric2039 x.a x.b x.r) x.r)

end RectangularH3.DotFiniteCoverage2039.FormerFlowNumeric
