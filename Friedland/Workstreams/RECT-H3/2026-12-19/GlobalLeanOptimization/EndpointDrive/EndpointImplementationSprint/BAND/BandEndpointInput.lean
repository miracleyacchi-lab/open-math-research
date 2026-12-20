import Target

namespace RectangularH3.LowDeficit.BAND

structure EndpointInput where
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  seed : Nat
  lag : Nat
  peak : Nat
  columns : Nat
  deriving DecidableEq, Repr

def EndpointInput.inScope (x : EndpointInput) : Bool :=
  let L := x.a + x.b - 2
  let f := x.e - L
  decide (13 ≤ x.a ∧ x.a ≤ x.b ∧ x.b ≤ 64 ∧ L+5 ≤ x.c ∧
    x.c < (x.a-1)*(x.b-1) ∧ 2*x.b < x.e ∧ x.e ≤ 3*x.b ∧
    x.e = x.a*x.b*L/(L+x.c) ∧ 0 < f ∧
    1 ≤ x.seed ∧ x.seed ≤ 12 ∧ x.lag ≤ 6*f ∧ x.columns = x.c*f)

end RectangularH3.LowDeficit.BAND
