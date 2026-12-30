import FBFormerFlowNumeric2039
import FinitePostDPExecutableArithmetic2039

/-! SOURCE ONLY: exact literal original Cells92.Layout92.Levels/Gate92
    arithmetic, recovered from the pinned original Remainder269 AST.
    A positive beta witness is sufficient; no completeness or negative inference. -/
namespace RectangularH3.DotFiniteCoverage2039.FormerCharge92Numeric

def Levels (β k z : Nat) : Prop :=
  (β=1 ∧ 94≤k ∧ z≤2*k+25) ∨
  (β=2 ∧ 66≤k ∧ z≤2*k+23) ∨
  (β=3 ∧ 57≤k ∧ z≤2*k+24) ∨
  (β=4 ∧ 49≤k ∧ z≤2*k+23) ∨
  (β=5 ∧ 49≤k ∧ z≤2*k+29) ∨
  (β=7 ∧ 45≤k ∧ z≤2*k+39) ∨
  (β=11 ∧ 45≤k ∧ z≤2*k+60)

instance (β k z : Nat) : Decidable (Levels β k z) := by
  unfold Levels
  infer_instance

def Gate92 (β a b c r : Nat) : Prop :=
  let l:=a+b-2
  let q:=r/c
  let e:=a*b-r
  let z:=l/2+1
  5≤c ∧ a≤b ∧ 2*r+(β+9)*c≤c*b ∧ 2*r≤c*(a+2) ∧
  q+(β+9)≤a ∧ c*e≤r*l ∧ Levels β q z ∧
  ((l%2=0 ∧ e%2=1) ∨ c*FormerFlowNumeric.light l e q≤(r-c*q)*FormerFlowNumeric.scale l e q)

instance (β a b c r : Nat) : Decidable (Gate92 β a b c r) := by
  unfold Gate92
  dsimp only
  infer_instance

/-- Actual Charge92.accepts uses ONLY the permuted orientation β,b,c,a,r.
    Search its explicit level labels; no guessed all-orientation variant. -/
def hit2039 (x : RankRow2039) : Bool :=
  [1,2,3,4,5,7,11].any fun β =>
    decide (Gate92 β x.b (rankHighNumeric2039 x.a x.b x.r) x.a x.r)
end RectangularH3.DotFiniteCoverage2039.FormerCharge92Numeric
