import FBShiftedHallExistingCheckPlan
open Finset RectangularH3.DotFBWeighted
local notation "expectedV" => RectangularH3.expected
local notation "deficitV" => RectangularH3.deficit
local notation "LV" => RectangularH3.L
local notation "scanV" => RectangularH3.Upper.Ridge.WideV24.scanV
local notation "doneV" => RectangularH3.Reduction980.done1161
local notation "verifiesV" => RectangularH3.Upper.Move.V24Integer.verifies
local notation "byteV" => RectangularH3.AppendixV.Table.byte
local notation "flagV" => RectangularH3.AppendixV.Table.flag
example {a b j E:ℕ} {o:Fin b} {q p u v:Fin b→ℕ} (hit:ShiftedHallRows a j E o q p u v) :
    ∃ U V:Fin b→Finset (Fin (a-(j+1))), RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V :=
  exists_firstPlan_of_shifted_hall_rows hit
example {a b E j:ℕ} {o:Fin b} {q p u v:Fin b→ℕ} (hit:ShiftedHallRows a j E o q p u v)
    (o0:o.val=0) (qd:q o<256) (jd:j<256) :
    ∃ Q P C D:ℕ, verifiesV a b E j (byteV Q) (byteV P) (flagV (a-(j+1)) C) (flagV (a-(j+1)) D)=true :=
  shiftedHallRows_verifies hit o0 qd jd
example {a b c j t:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:ShiftedHallRows a j (deficitV a b c) o q p u v) (o0:o.val=0)
    (qd:q o<256) (jd:j<256)
    (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c) (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c :=
  done1161_of_shifted_hall_rows hit o0 qd jd ha ab edge big hj ka len room mass tj terminal screen
example {a b c j t:ℕ} {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:ShiftedHallRows a j (deficitV a b c) o q p u v) (o0:o.val=0) (abyte:a<256)
    (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c) (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c :=
  done1161_of_shifted_hall_rows_small_a hit o0 abyte ha ab edge big hj ka len room mass tj terminal screen
#check @exists_firstPlan_of_shifted_hall_rows
#check @shiftedHallRows_verifies
#check @done1161_of_shifted_hall_rows
#check @done1161_of_shifted_hall_rows_small_a
#print axioms exists_firstPlan_of_shifted_hall_rows
#print axioms shiftedHallRows_verifies
#print axioms done1161_of_shifted_hall_rows
#print axioms done1161_of_shifted_hall_rows_small_a
