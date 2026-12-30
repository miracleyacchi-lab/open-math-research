import FinitePostDPFC985Numeric2039

/-! SOURCE ONLY: supplied original FC985 interval witness. A lookup is positive
    proposal only; no candidate survivor equality and no Bank89 alternative. -/
namespace RectangularH3.DotFiniteCoverage2039.FC985Numeric
structure Supplied985Witness2039 where
  j : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def suppliedHit2039 (x : RankRow2039) (w : Supplied985Witness2039) : Bool :=
  let a := x.a
  let b := x.b
  let r := x.r
  let E := a*b-r
  decide (7≤a ∧ LNumeric2039 a b+5≤rankHighNumeric2039 a b r ∧
    2*LNumeric2039 a b≤E ∧ w.lo≤E ∧ E≤w.hi) &&
    (bill a b w.lo w.hi w.j && (feas a b w.lo w.j || fan a b w.lo w.j))

end RectangularH3.DotFiniteCoverage2039.FC985Numeric
