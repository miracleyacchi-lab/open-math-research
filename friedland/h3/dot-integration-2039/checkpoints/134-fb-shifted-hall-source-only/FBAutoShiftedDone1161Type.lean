import FBAutoShiftedDone1161
open RectangularH3.DotFBWeighted
local notation "expectedV" => RectangularH3.expected
local notation "deficitV" => RectangularH3.deficit
local notation "LV" => RectangularH3.L
local notation "scanV" => RectangularH3.Upper.Ridge.WideV24.scanV
local notation "doneV" => RectangularH3.Reduction980.done1161
example {a b c j t:ℕ}
    (hit:autoShiftedHallRowsCheck a (b-1) (deficitV a b c) j=true)
    (abyte:a<256) (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c)
    (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c := autoShiftedHallRowsCheck_done1161_b hit abyte ha ab edge big hj ka len room mass tj terminal screen
#check @autoShiftedHallRowsCheck_done1161
#check @autoShiftedHallRowsCheck_done1161_b
#print axioms autoShiftedHallRowsCheck_done1161
#print axioms autoShiftedHallRowsCheck_done1161_b
