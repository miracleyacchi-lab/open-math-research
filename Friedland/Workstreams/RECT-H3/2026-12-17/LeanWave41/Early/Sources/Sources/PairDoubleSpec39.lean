import SplitRaw26

/-! The two actual low-only crossed columns. Both use the very same v. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
variable {I J K R A B C : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]

def doubleMat {F : Type} [Mul F] [Zero F]
    (p : Par I J K R A B C → F) (v : K → F) (d e : C) :
    Matrix (Row I J K) (Col I J K R A B C ⊕ Bool) F
  | row, .inl col => matrix p row col
  | (i,j,k), .inr true => x p (.inr (.inr d)) i * y p (.inr (.inr e)) j * v k
  | (i,j,k), .inr false => x p (.inr (.inr e)) i * y p (.inr (.inr d)) j * v k

def Double (I J K R A B C : Type) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    (d e : C) : Prop :=
  ∃ (p : Par I J K R A B C → ℂ) (v : K → ℂ),
    Function.Surjective (doubleMat p v d e).mulVec

#print axioms doubleMat
#print axioms Double
end
end RectangularH3.Split26.Pair39
