import U4OriginalCut100PhysicalDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @V24Central.Cut100
#check @V24Central.gridCut100
#print axioms V24Central.gridCut100
example {a b c r t m D sig A S n l : ℕ}
 (hr : expected a b c = r)
 (cert : V24Central.Cut100 a b c r t m D sig A S n l) : GridSpan a b c r :=
 V24Central.gridCut100 hr cert
