import Grid700
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 160000000
set_option maxRecDepth 250000
set_option exponentiation.threshold 32000000

def edge701 (x:Record655) : Bool := decide (L x.a x.b+5 ≤ x.c)
theorem edges701 : Table680.table.all edge701=true := by decide +kernel

theorem rows701 (x:Record655) (hx:x∈Table680.table) :
    GridSpan x.a x.b x.c (expected x.a x.b x.c) :=
  grid700 (of_decide_eq_true (List.all_eq_true.mp edges701 x hx))
    (Table680.checked x hx) (short682 x hx)

theorem boundary701 : GridSpan 48 48 289 1739 :=
  grid700 (by decide) paidInputs679.1 small674

#print axioms rows701
#print axioms boundary701
#check Link.actualReduced668
#print Backwards107.YearEnd.RootPortFourth198
end RectangularH3.Upper.Ridge
