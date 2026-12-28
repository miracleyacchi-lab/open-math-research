import Init
namespace RectangularH3.Gale.Paper661ExactMinimalPrivateDec28
/-- Actual least nonnegative p paying the middle original inequality.
No rounding up of the native d, m or s. -/
def leastPrivate (d m s:Nat):Nat := (d-(m+1)+(s-1))/s

theorem pmin_pays_middle_and_is_minimal {d m s:Nat}(sp:0<s):
    d≤leastPrivate d m s*s+m+1 ∧
    ∀q:Nat,d≤q*s+m+1→leastPrivate d m s≤q:=by
  let n:=d-(m+1)
  let p:=leastPrivate d m s
  have eq:(n+(s-1))%s+s*p=n+(s-1):=Nat.mod_add_div _ _
  have r:(n+(s-1))%s<s:=Nat.mod_lt _ sp
  have pm:p*s=s*p:=Nat.mul_comm _ _
  have pay:n≤p*s:=by omega
  have high:p*s≤n+(s-1):=by omega
  refine ⟨by dsimp [n] at pay;omega,?_⟩
  intro q h
  have nle:n≤q*s:=by dsimp [n];omega
  apply Nat.le_of_not_gt
  intro bad
  have mon:(q+1)*s≤p*s:=Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at mon
  omega

theorem pmin_is_zero_iff_the_actual_middle_bill_needs_no_private_row
 {d m s:Nat}(sp:0<s):leastPrivate d m s=0 ↔ d≤m+1:=by
 constructor
 · intro z
   have pay: d≤leastPrivate d m s*s+m+1:=(pmin_pays_middle_and_is_minimal sp).1
   rw [z,Nat.zero_mul,Nat.zero_add] at pay
   exact pay
 · intro h
   have z:d-(m+1)=0:=by omega
   unfold leastPrivate
   rw [z,Nat.zero_add]
   exact Nat.div_eq_of_lt (by omega)

theorem pmin_is_genuinely_positive_iff_the_original_middle_bill_requires_a_private_row
 {d m s:Nat}(sp:0<s):0<leastPrivate d m s ↔ m+1<d:=by
 have eq:=pmin_is_zero_iff_the_actual_middle_bill_needs_no_private_row (d:=d) (m:=m) sp
 omega

/-- Feasibility of the first two original (11) inequalities is exactly
an integer remainder test, not a heuristic search over p. -/
theorem original_two_private_bills_iff_exact_modulo {d m s:Nat}(sp:0<s)(sd:s≤d)(sm:s≤m):
    (∃p:Nat,p*s≤d-s ∧ d-s-p*s≤m-s+1) ↔ d%s≤m-s+1:=by
  let t:=d-s
  let q:=t/s
  have mod:t%s=d%s:=(Nat.mod_eq_sub_mod sd).symm
  have mul:q*s≤t:=Nat.div_mul_le_self _ _
  have dd:t%s+s*q=t:=Nat.mod_add_div _ _
  have comm:q*s=s*q:=Nat.mul_comm _ _
  have exactRem:t-q*s=d%s:=by omega
  constructor
  · rintro ⟨p,cap,pay⟩
    have pLe:p≤q:=(Nat.le_div_iff_mul_le sp).mpr cap
    have pm:p*s≤q*s:=Nat.mul_le_mul_right _ pLe
    change t-p*s≤m-s+1 at pay
    omega
  · intro modLe
    exact ⟨q,mul,by rw [exactRem];exact modLe⟩

/-- When the two bills are feasible, the least middle-paying p is a
witness of BOTH original inequalities. -/
theorem minimal_p_satisfies_both_original_private_bills_iff {d m s:Nat}(sp:0<s)(sd:s≤d)(sm:s≤m):
    (leastPrivate d m s*s≤d-s ∧ d-s-leastPrivate d m s*s≤m-s+1) ↔ d%s≤m-s+1:=by
  constructor
  · intro h
    exact (original_two_private_bills_iff_exact_modulo sp sd sm).mp ⟨_,h⟩
  · intro rem
    obtain ⟨q,cap,pay⟩:=(original_two_private_bills_iff_exact_modulo sp sd sm).mpr rem
    have middle:d≤q*s+m+1:=by omega
    have pr:=pmin_pays_middle_and_is_minimal (d:=d) (m:=m) sp
    have cap':leastPrivate d m s*s≤q*s:=Nat.mul_le_mul_right _ (pr.2 q middle)
    exact ⟨by omega,by have first:=pr.1;omega⟩

/-- Exact unrounded width bound: with a≤b and E=md+s=L+d,
twice the required mark number minus two is bounded by (m−1)d+s. -/
theorem actual_original_axis_mark_cap_from_an_exact_double_bill
 {a b d E m s p:Nat}(a2:2≤a)(ab:a≤b)(m1:1≤m)(em:E=m*d+s)(de:E=a+b-2+d)
 (double:2*((p+2)*m)≤(m-1)*d+s): (p+2)*m+1≤b:=by
 have x:(m-1+1)*d=m*d:=by rw [Nat.sub_add_cancel m1]
 rw [Nat.add_mul,Nat.one_mul] at x
 omega

/-- For s>=4 the third mark cap is automatic from the other *original*
first bill and m>=s. This is a numeric statement only. -/
theorem every_s_at_least_four_has_the_exact_double_mark_bill
 {d m s p:Nat}(s4:4≤s)(sm:s≤m)(sd:s≤d)(cap:p*s≤d-s):
 2*((p+2)*m)≤(m-1)*d+s:=by
 have mon:(p+1)*s≤d:=by rw [Nat.add_mul,Nat.one_mul];omega
 have pay:(m-1)*((p+1)*s)≤(m-1)*d:=Nat.mul_le_mul_left _ mon
 have four:4*((m-1)*(p+1)+1)≤s*((m-1)*(p+1)+1):=Nat.mul_le_mul_right _ s4
 have baseEq:(m-1)*((p+1)*s)+s=s*((m-1)*(p+1)+1):=by
   calc
    (m-1)*((p+1)*s)+s=((m-1)*(p+1))*s+s:=by rw[Nat.mul_assoc]
    _=s*((m-1)*(p+1))+s:=by rw[Nat.mul_comm ((m-1)*(p+1)) s]
    _=s*((m-1)*(p+1)+1):=by rw[Nat.mul_add,Nat.mul_one]
 have mm:m≤2*(m-1):=by omega
 have hh:p*m≤p*(2*(m-1)):=Nat.mul_le_mul_left _ mm
 have eq:p*(2*(m-1))=2*(p*(m-1)):=by
   calc p*(2*(m-1))=(p*2)*(m-1):=(Nat.mul_assoc ..).symm
        _=(2*p)*(m-1):=by rw[Nat.mul_comm p 2]
        _=2*(p*(m-1)):=Nat.mul_assoc ..
 have hh':p*m≤2*(p*(m-1)):=by rw [eq] at hh;exact hh
 have targ:2*((p+2)*m)≤4*((m-1)*(p+1)+1):=by
   rw [Nat.mul_comm (m-1) (p+1)]
   simp only [Nat.add_mul,Nat.one_mul]
   omega
 omega

/-- At the borderline residue three, minimality of p removes the only
p=1 exception, and d>=5 removes the p=0,d=4 exception. No assumption
on a new geometry or external all-row rank is made. -/
theorem s_three_minimal_p_has_exact_double_mark_bill
 {d m:Nat}(d5:5≤d)(m7:7≤m)
 (cap:leastPrivate d m 3*3≤d-3):
 2*((leastPrivate d m 3+2)*m)≤(m-1)*d+3:=by
 let p:=leastPrivate d m 3
 have pc:p*3≤d-3:=cap
 change 2*((p+2)*m)≤(m-1)*d+3
 by_cases p0:p=0
 · have q:(m-1)*5≤(m-1)*d:=Nat.mul_le_mul_left _ d5
   rw [p0];omega
 by_cases p1:p=1
 · have dd:m+1<d:=by
     apply Nat.lt_of_not_ge
     intro h
     have n:d-(m+1)=0:=by omega
     have zero:p=0:=by
       dsimp [p,leastPrivate];rw [n]
       decide
     omega
   have d7:7≤d:=by omega
   have q:(m-1)*7≤(m-1)*d:=Nat.mul_le_mul_left _ d7
   rw [p1];omega
 · have p2:2≤p:=by omega
   have mono:(p+1)*3≤d:=by rw [Nat.add_mul,Nat.one_mul];omega
   have q:(m-1)*((p+1)*3)≤(m-1)*d:=Nat.mul_le_mul_left _ mono
   have mp:p*(m-1)+p=p*m:=by
     calc p*(m-1)+p=p*((m-1)+1):=by rw[Nat.mul_add,Nat.mul_one]
          _=p*m:=by rw[Nat.sub_add_cancel (by omega:1≤m)]
   have h6:(p-1)*6≤(p-1)*m:=Nat.mul_le_mul_left _ (by omega)
   have pm:(p-1)*m+m=p*m:=by
     calc (p-1)*m+m=((p-1)+1)*m:=by rw [Nat.add_mul,Nat.one_mul]
          _=p*m:=by rw[Nat.sub_add_cancel (by omega:1≤p)]
   have bill:m+3*p≤p*m:=by omega
   have rightEq:(m-1)*((p+1)*3)+3=3*(p*(m-1))+3*m:=by
     calc
      (m-1)*((p+1)*3)+3=((m-1)*(p+1))*3+3:=by rw[Nat.mul_assoc]
      _=((p+1)*(m-1))*3+3:=by rw[Nat.mul_comm (m-1) (p+1)]
      _=(p*(m-1)+(m-1))*3+3:=by rw[Nat.add_mul,Nat.one_mul]
      _=3*(p*(m-1))+3*m:=by
        rw[Nat.add_mul,Nat.mul_comm (p*(m-1)) 3,Nat.mul_comm (m-1) 3];omega
   have target:2*((p+2)*m)≤(m-1)*((p+1)*3)+3:=by
     rw [rightEq,Nat.add_mul]
     omega
   omega
/-- On the genuine dimensions, d>=5,m>=7,s>=3, all three
original (11) bills have a witness iff the single exact remainder
inequality holds. The witness is the least p; p>0 is explicitly kept
separate from p=0. No geometry is assumed or asserted here. -/
theorem actual_original_three_private_bills_exact_remainder_criterion
 {a b d E m s:Nat}(a2:2≤a)(ab:a≤b)(hd:5≤d)(m7:7≤m)
 (s3:3≤s)(sd:s<d)(sm:s≤m)(mass:E=m*d+s)(shape:E=a+b-2+d):
 (∃p:Nat,p*s≤d-s ∧ d-s-p*s≤m-s+1 ∧ (p+2)*m+1≤b) ↔
 d%s≤m-s+1:=by
 have sp:0<s:=by omega
 constructor
 · rintro ⟨p,h1,h2,_⟩
   exact (original_two_private_bills_iff_exact_modulo sp sd.le sm).mp ⟨p,h1,h2⟩
 · intro h
   have bills:=(minimal_p_satisfies_both_original_private_bills_iff sp sd.le sm).mpr h
   have double:2*((leastPrivate d m s+2)*m)≤(m-1)*d+s:=by
     by_cases s4:4≤s
     · exact every_s_at_least_four_has_the_exact_double_mark_bill s4 sm sd.le bills.1
     · have three:s=3:=by omega
       subst s
       exact s_three_minimal_p_has_exact_double_mark_bill hd m7 bills.1
   exact ⟨_,bills.1,bills.2,actual_original_axis_mark_cap_from_an_exact_double_bill a2 ab (by omega) mass shape double⟩
end RectangularH3.Gale.Paper661ExactMinimalPrivateDec28
