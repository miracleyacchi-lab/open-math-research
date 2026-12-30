import FinitePostDPExecutableArithmetic2039
import Mathlib.Algebra.Order.Floor.Div

/-! SOURCE ONLY: exact original ThirdV36.Corr715 and Total1241.ready1241.
    Restrict the sufficient checker to the only relevant FA small-width
    side b≤43. No negative answer is a proof of nonmembership. -/
namespace RectangularH3.DotFiniteCoverage2039.FormerReadyNumeric

def K715 (E r d L : Nat) : Nat :=
  max ((E*E) ⌈/⌉ (d*L)) ((E*r) ⌈/⌉ (d*(r-E)))

def Corr715 (a b E r d L : Nat) : Prop :=
  let k := K715 E r d L
  let t := k ⌈/⌉ (a-2)
  let D := d+(a-2)
  d≤L ∧ 2*E≤r ∧ t*D≤b-k ∧ D+t*d≤b-k

instance (a b E r d L : Nat) : Decidable (Corr715 a b E r d L) := by
  unfold Corr715
  dsimp only
  infer_instance

def hit2039 (x : RankRow2039) : Bool :=
  let l := LNumeric2039 x.a x.b
  let e := x.a*x.b-x.r
  let d := e-l
  decide (x.b≤43 ∧ 0<d ∧ Corr715 x.a x.b e x.r d l)
end RectangularH3.DotFiniteCoverage2039.FormerReadyNumeric
