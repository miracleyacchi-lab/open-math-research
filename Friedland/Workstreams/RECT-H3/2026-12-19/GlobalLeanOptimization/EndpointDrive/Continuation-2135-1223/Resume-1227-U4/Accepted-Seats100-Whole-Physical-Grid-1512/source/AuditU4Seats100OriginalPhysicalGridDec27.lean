import U4Seats100OriginalPhysicalGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @Seats100.grid
#print axioms Seats100.grid
-- Explicitly recheck the entire original physical consumer type.
example {a b t : ℕ} (ha:13≤a)(wide:100≤b)(hfit:u5OriginalRealTwoPacketSeatsDec26 a b t)(tiny:U5PositiveLowPhysicalCoreDec26 a b t) :
 let c:=L a b+t; GridSpan a b c (expected a b c) :=
 Seats100.grid ha wide hfit tiny
