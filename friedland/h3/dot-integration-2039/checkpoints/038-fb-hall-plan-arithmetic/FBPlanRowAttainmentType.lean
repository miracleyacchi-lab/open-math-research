import FBPlanRowAttainment
open RectangularH3.DotFBWeighted
example (a m d j q p W v:ℕ) (hd:1≤d)
    (Wexact:W+p+1+(d-1)*(j+1)=a+(d-1)*q)
    (hpv:p+v≤q) (hp:p≤j) (hdv:d*v≤W) (hfit:W≤m+(d-1)*v)
    (hcap:p+W+d≤a+(d-1)*v) (hthreshold:q≤j+1+v) :
    ∃ u:ℕ, u+v≤m ∧ p+v≤q ∧ p≤j ∧ p+u+v+d≤a ∧
      p+u+v+1+(j+1+v-q)*(d-1)=a ∧ u+d*v=W := row_charge_attained a m d j q p W v hd Wexact hpv hp hdv hfit hcap hthreshold
example (n k:ℕ) (hk:0<k) : n≤k*rowCeil n k := rowCeil_spec n k hk
example (a m d j q p W:ℕ) (hd:2≤d)
    (Wexact:W+p+1+(d-1)*(j+1)=a+(d-1)*q)
    (hpv:p+rowMinV a m d j q p W≤q) (hp:p≤j)
    (hdv:d*rowMinV a m d j q p W≤W) :
    let v:=rowMinV a m d j q p W
    ∃ u:ℕ, u+v≤m ∧ p+v≤q ∧ p≤j ∧ p+u+v+d≤a ∧
      p+u+v+1+(j+1+v-q)*(d-1)=a ∧ u+d*v=W := row_charge_attained_min a m d j q p W hd Wexact hpv hp hdv
#check @row_charge_attained
#check @rowCeil_spec
#check @row_charge_attained_min
#print axioms row_charge_attained
#print axioms rowCeil_spec
#print axioms row_charge_attained_min
