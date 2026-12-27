import U4MiddleTwoOriginalWholeGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @V24Central.short2
#print axioms V24Central.short2
example {a b c : ℕ} (ha : 25≤a) (bw : 2*a≤b) (upper : b<4*a) (hb : 100≤b)
 (lo : L a b+14≤c) (z : 3*a≤b ∨ L a b+20≤c)
 (small : 2*(expected a b c/a)-b<14)
 (cut : c-L a b ≤ 2*(expected a b c/a)-b+32) :
 GridSpan a b c (expected a b c) := V24Central.short2 ha bw upper hb lo z small cut
