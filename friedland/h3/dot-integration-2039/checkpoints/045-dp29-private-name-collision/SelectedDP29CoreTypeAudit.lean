import SelectedActualDP29Core2039
#check (RectangularH3.V24Central.DP29.fast : Nat → Nat → Nat → Nat → Nat → Bool)
#check @RectangularH3.V24Central.DP29.fastGrid
example {a b c k w : Nat} (h : RectangularH3.V24Central.DP29.fast a b c k w = true) :
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c) :=
  RectangularH3.V24Central.DP29.fastGrid h
#print axioms RectangularH3.V24Central.DP29.fastGrid
#print axioms RectangularH3.V24Central.DP29.fast
