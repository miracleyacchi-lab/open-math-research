import U5VerifiedOriginalUpperFifthIntegersDec27
open RectangularH3
example {a b E L j active : ℕ} (ha : 20≤a) (hj : 3≤j) (ja : 3*j≤a+2) (len:L+2=a+b) (hx:((j:ℤ)-1)*L≤E+5) (hy:E+j+2≤b*(j-1)+active+1) : (j+1)^2≤active ∧ j*(j+1)*(a-j-2)≤active*(a-2*j) := V28Fifth.roster ha hj ja len hx hy
#check @RectangularH3.V24Peak.bound
#print axioms RectangularH3.V24Peak.bound
#check @RectangularH3.V24Peak.activeCost
#print axioms RectangularH3.V24Peak.activeCost
#check @RectangularH3.V28Fifth.bound
#print axioms RectangularH3.V28Fifth.bound
#check @RectangularH3.V28Fifth.activeCost
#print axioms RectangularH3.V28Fifth.activeCost
#check @RectangularH3.V28Fifth.labels
#print axioms RectangularH3.V28Fifth.labels
#check @RectangularH3.V28Fifth.ceilInput
#print axioms RectangularH3.V28Fifth.ceilInput
#check @RectangularH3.V28Fifth.roster
#print axioms RectangularH3.V28Fifth.roster
