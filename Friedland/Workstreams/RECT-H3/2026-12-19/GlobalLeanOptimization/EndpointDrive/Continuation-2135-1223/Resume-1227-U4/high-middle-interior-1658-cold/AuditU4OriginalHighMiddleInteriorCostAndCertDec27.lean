import U4OriginalHighMiddleInteriorCostAndCertDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @V24Central.interiorCost
#print axioms V24Central.interiorCost
#check @V24Central.interiorCert
#print axioms V24Central.interiorCert
#check @V24Central.interior
#print axioms V24Central.interior
example {a b c:ℕ}(ha:220≤a)(ab:a≤b)(hb:480≤b)
 (lt:b≤2*(c-L a b))(rt:c+135≤2*L a b):
 GridSpan a b c (expected a b c) := V24Central.interior ha ab hb lt rt
