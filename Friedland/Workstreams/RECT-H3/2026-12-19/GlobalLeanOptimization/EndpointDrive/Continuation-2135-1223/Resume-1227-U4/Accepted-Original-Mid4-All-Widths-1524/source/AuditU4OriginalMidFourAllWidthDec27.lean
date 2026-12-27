import U4OriginalMidFourAllWidthDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @V24Central.gridFromTwo100
#print axioms V24Central.gridFromTwo100
#check @V24Central.mid4
#print axioms V24Central.mid4
example {a b c : ℕ} (ha : 25≤a) (wide : 4*a≤b)
 (lo : L a b+13≤c) (cap : c≤L a b+27) : GridSpan a b c (expected a b c) :=
 V24Central.mid4 ha wide lo cap
