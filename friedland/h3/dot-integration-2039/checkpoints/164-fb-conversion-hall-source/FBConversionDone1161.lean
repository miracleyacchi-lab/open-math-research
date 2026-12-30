import FBConversionHallRows
import FBHallExistingCheckPlan

/- SOURCE ONLY deterministic arithmetic coverage of the already-existing
actual done1161 guard, using accepted original verifier/checkPlan theorem.
Failure of the sufficient test is inconclusive; no true residual claim. -/
namespace RectangularH3.DotFBWeighted
local notation "expectedV" => RectangularH3.expected
local notation "deficitV" => RectangularH3.deficit
local notation "LV" => RectangularH3.L
local notation "scanV" => RectangularH3.Upper.Ridge.WideV24.scanV
local notation "doneV" => RectangularH3.Reduction980.done1161

/-- All original numeric/scan hypotheses and the now fully determined finite
arithmetic row screen certify positive membership in the old done1161 cut. -/
theorem convertedHallRowsCheck_done1161 {a n c j t level:ℕ}
    (hit:convertedHallRowsCheck a n (deficitV a (n+1) c) j level=true)
    (abyte:a<256) (ha:7≤a) (ab:a≤n+1) (edge:LV a (n+1)+5≤c)
    (big:LV a (n+1)≤deficitV a (n+1) c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a (n+1))
    (room:deficitV a (n+1) c+(j+2)≤expectedV a (n+1) c)
    (mass:deficitV a (n+1) c≤(j+1)*(LV a (n+1)-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a (n+1) c≤(t+1)*(LV a (n+1)-(t+1)+1))
    (screen:scanV (LV a (n+1)) (deficitV a (n+1) c) c (expectedV a (n+1) c) j t=true) :
    doneV a (n+1) c := by
  exact done1161_of_hall_rows_small_a (convertedHallRowsCheck_sound _ _ _ _ _ hit)
    (by simp) abyte ha ab edge big hj ka len room mass tj terminal screen

/-- Ordinary original shape notation, b≥a≥7 made explicit; the deterministic
screen uses n=b−1 and the same actual deficit. -/
theorem convertedHallRowsCheck_done1161_b {a b c j t level:ℕ}
    (hit:convertedHallRowsCheck a (b-1) (deficitV a b c) j level=true)
    (abyte:a<256) (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c)
    (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c := by
  have bEq:b-1+1=b:=Nat.sub_add_cancel (by omega)
  have h:doneV a (b-1+1) c:=convertedHallRowsCheck_done1161 (n:=b-1) (j:=j) (t:=t) (level:=level)
    (by simpa only [bEq] using hit) abyte ha
    (by simpa only [bEq] using ab) (by simpa only [bEq] using edge)
    (by simpa only [bEq] using big) hj ka (by simpa only [bEq] using len)
    (by simpa only [bEq] using room) (by simpa only [bEq] using mass) tj
    (by simpa only [bEq] using terminal) (by simpa only [bEq] using screen)
  simpa only [bEq] using h
theorem conversionHallRowsCheck_done1161_b {a b c j t:ℕ}
    (hit:conversionHallRowsCheck a (b-1) (deficitV a b c) j=true)
    (abyte:a<256) (ha:7≤a) (ab:a≤b) (edge:LV a b+5≤c)
    (big:LV a b≤deficitV a b c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a b)
    (room:deficitV a b c+(j+2)≤expectedV a b c)
    (mass:deficitV a b c≤(j+1)*(LV a b-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a b c≤(t+1)*(LV a b-(t+1)+1))
    (screen:scanV (LV a b) (deficitV a b c) c (expectedV a b c) j t=true) :
    doneV a b c := by
  unfold conversionHallRowsCheck at hit
  obtain ⟨level,_,h⟩:=List.any_eq_true.mp hit
  exact convertedHallRowsCheck_done1161_b (level:=level) h abyte ha ab edge big hj ka len room mass tj terminal screen

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.convertedHallRowsCheck_done1161
#print axioms RectangularH3.DotFBWeighted.convertedHallRowsCheck_done1161_b
#print axioms RectangularH3.DotFBWeighted.conversionHallRowsCheck_done1161_b
