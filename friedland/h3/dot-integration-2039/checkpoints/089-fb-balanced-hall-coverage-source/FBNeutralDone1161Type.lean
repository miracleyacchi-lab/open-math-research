import FBNeutralDone1161
open RectangularH3.DotFBWeighted
local notation "expectedV" => RectangularH3.expected
local notation "deficitV" => RectangularH3.deficit
local notation "LV" => RectangularH3.L
local notation "scanV" => RectangularH3.Upper.Ridge.WideV24.scanV
local notation "doneV" => RectangularH3.Reduction980.done1161
example {a b j E k Δ c t:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) (o0:o.val=0)
    (hk:0<k) (hd:2≤q o) (haHeight:q o≤a)
    (paylo:k*neutralLo a (q o) j≤Δ) (payhi:Δ≤k*q o)
    (newE:E+Δ=deficitV a (b+k) c)
    (abyte:a<256) (ha:7≤a) (ab:a≤b+k) (edge:LV a (b+k)+5≤c)
    (big:LV a (b+k)≤deficitV a (b+k) c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a (b+k))
    (room:deficitV a (b+k) c+(j+2)≤expectedV a (b+k) c)
    (mass:deficitV a (b+k) c≤(j+1)*(LV a (b+k)-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a (b+k) c≤(t+1)*(LV a (b+k)-(t+1)+1))
    (screen:scanV (LV a (b+k)) (deficitV a (b+k) c) c (expectedV a (b+k) c) j t=true) :
    doneV a (b+k) c := done1161_of_neutral_interval_min hit o0 hk hd haHeight paylo payhi newE abyte ha ab edge big hj ka len room mass tj terminal screen
#check @done1161_of_neutral_interval
#check @done1161_of_neutral_interval_min
#print axioms done1161_of_neutral_interval
#print axioms done1161_of_neutral_interval_min
