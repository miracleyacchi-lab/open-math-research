import FourRootScheduleM1520
import FourOrdinaryBySchedules1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Both general ordinary V24 budgets, on exactly the same original
labels. First choose each monomial degree, then intersect the two
nonempty actual raw rank opens and the one global distinct-slope open. -/
theorem ordinary_two_side_grid1442 {b c m n D Q k l k' l':ℕ}
    (hD:0<D) (hQ:0<Q) (hk:D+2≤k) (hk':Q+2≤k')
    (hkb:k<b) (hk'b:k'<b) (hb:k+D-1≤b) (hb':k'+Q-1≤b)
    (hm:m=b+D) (hn:n=b+Q) (hnk:n=2*b-k) (hmk:m=2*b-k')
    (hc:c=n+l) (hc':c=m+l') (hl:0<l) (hl':0<l')
    (hlm:l≤m) (hl'n:l'≤n) (hcap:k*l≤(D+2)*m) (hcap':k'*l'≤(Q+2)*n) :
    GridSpan 4 b c (m+n) := by
  have hS:=root_schedule_m1520 hl hlm hD hk hcap
  have hS':=root_schedule_m1520 hl' hl'n hQ hk' hcap'
  exact ordinary_two_side_by_schedules1520 hD hQ hk hk' hkb hk'b hb hb' hm hn hnk hmk hc hc'
    hS hS'

theorem ordinary_even_grid1442 {b c m D k l:ℕ}
    (hD:0<D) (hk:D+2≤k) (hb:b=k+D) (hm:m=b+D) (hc:c=m+l)
    (hl:0<l) (hlm:l≤m) (hcap:k*l≤(D+2)*m) : GridSpan 4 b c (2*m) := by
  have h:=ordinary_two_side_grid1442 (m:=m) (n:=m) (D:=D) (Q:=D)
    (k:=k) (k':=k) (l:=l) (l':=l)
    hD hD hk hk (by omega) (by omega) (by omega) (by omega) hm hm
    (by omega) (by omega) hc hc hl hl hlm hlm hcap hcap
  simpa [two_mul] using h

theorem ordinary_odd_grid1442 {b c m D k l:ℕ}
    (hD:0<D) (hk:D+2≤k) (hb:b=k+D+1) (hm:m=b+D) (hc:c=m+1+l)
    (hl:0<l) (hlm:l≤m) (hcap:k*l≤(D+2)*m)
    (hcap':(k+1)*(l+1)≤(D+3)*(m+1)) : GridSpan 4 b c (2*m+1) := by
  have h:=ordinary_two_side_grid1442 (m:=m) (n:=m+1) (D:=D) (Q:=D+1)
    (k:=k) (k':=k+1) (l:=l) (l':=l+1)
    hD (by omega) hk (by omega) (by omega) (by omega) (by omega) (by omega) hm (by omega)
    (by omega) (by omega) hc (by omega) hl (by omega) hlm (by omega) hcap (by simpa [Nat.add_assoc] using hcap')
  simpa [two_mul,Nat.add_assoc] using h

#print axioms ordinary_two_side_grid1442
#print axioms ordinary_even_grid1442
#print axioms ordinary_odd_grid1442
end
end RectangularH3.Four.V24
