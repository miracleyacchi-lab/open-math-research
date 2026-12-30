import FBAutoDone1161
import FBHallNeutralInterval
/- OPTIONAL source-only broad interval consumer, deliberately separated from
the direct deterministic Hall table to avoid unnecessary dependencies. -/
namespace RectangularH3.DotFBWeighted
local notation "expectedV" => RectangularH3.expected
local notation "deficitV" => RectangularH3.deficit
local notation "LV" => RectangularH3.L
local notation "scanV" => RectangularH3.Upper.Ridge.WideV24.scanV
local notation "doneV" => RectangularH3.Reduction980.done1161

/-- Exact interval coverage from a prior physical HallRows witness. For ANY
new width b+k and actual new deficit E+Δ in the neutral row interval, the
literal original numerical and scanV gates give the existing old exclusion.
No inference for failed arithmetic tests, no new true residual cut. -/
theorem done1161_of_neutral_interval {a b j E k Δ lo c t:ℕ}
    {o:Fin b} {q p u v:Fin b→ℕ}
    (hit:HallRows a j E o q p u v) (o0:o.val=0)
    (hk:0<k) (hlo:1≤lo) (haHeight:q o≤a)
    (base:1+(j+1-lo)*(q o-1)≤a) (paylo:k*lo≤Δ) (payhi:Δ≤k*q o)
    (newE:E+Δ=deficitV a (b+k) c)
    (abyte:a<256) (ha:7≤a) (ab:a≤b+k) (edge:LV a (b+k)+5≤c)
    (big:LV a (b+k)≤deficitV a (b+k) c)
    (hj:2≤j) (ka:j+1<a) (len:2*(j+1)-3+j≤LV a (b+k))
    (room:deficitV a (b+k) c+(j+2)≤expectedV a (b+k) c)
    (mass:deficitV a (b+k) c≤(j+1)*(LV a (b+k)-(j+1)+1))
    (tj:t≤j) (terminal:deficitV a (b+k) c≤(t+1)*(LV a (b+k)-(t+1)+1))
    (screen:scanV (LV a (b+k)) (deficitV a (b+k) c) c (expectedV a (b+k) c) j t=true) :
    doneV a (b+k) c := by
  obtain ⟨o',Q,P,U,V,oz,cert⟩:=hallRows_neutral_interval hit o0 hk hlo haHeight base paylo payhi
  rw [newE] at cert
  exact done1161_of_hall_rows_small_a cert oz abyte ha ab edge big hj ka len room mass tj terminal screen

/-- Same interval theorem with its literal least feasible positive neutral
height substituted, for d≥2. The new deficit interval is explicit. -/
theorem done1161_of_neutral_interval_min {a b j E k Δ c t:ℕ}
    {o:Fin b} {q p u v:Fin b→ℕ}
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
    doneV a (b+k) c := by
  have h:1≤neutralLo a (q o) j ∧ 1+(j+1-neutralLo a (q o) j)*(q o-1)≤a:=
    (neutralLo_iff a (q o) j (neutralLo a (q o) j) (by omega) hd).mp le_rfl
  exact done1161_of_neutral_interval hit o0 hk h.1 haHeight h.2 paylo payhi newE
    abyte ha ab edge big hj ka len room mass tj terminal screen

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.done1161_of_neutral_interval
#print axioms RectangularH3.DotFBWeighted.done1161_of_neutral_interval_min
