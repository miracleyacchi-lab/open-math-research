import M2PairOfTruePeriodGrids6592135V2
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.Gale
open scoped BigOperators
noncomputable section

/-- The last component receives exactly the ceiling of its own unrounded
surviving sender demand. Full components do not lose a single slot, even
if the original sender count is not a multiple of the period. -/
theorem u2_all_original_shared_rows_pay_exact_periods_and_at_most_one_genuine_tail_without_losing_any_of_the_initial_fractional_budget_dec27
 {x y u v s t : ℕ} (sp : 0<s) (vp : 0<v) (density : v*t=u*s) (pay:x*t≤y*s) :
 let q:=x/v; let j:=x%v; let k:=(j*t+(s-1))/s
 q*u+k≤y ∧ q*v+j=x ∧ j<v := by
 intro q j k
 have de : q*v+j=x := by simpa only [q,j,Nat.mul_comm] using Nat.div_add_mod x v
 have t0 : q*u*s+j*t=x*t := by
   calc
    _=q*(u*s)+j*t:=by ring
    _=q*(v*t)+j*t:=by rw [density]
    _=(q*v+j)*t:=by ring
    _=x*t:=by rw [de]
 have bound : q*u*s+j*t≤y*s := t0.trans_le pay
 have qle : q*u≤y := (Nat.mul_le_mul_right_iff sp).mp <| (Nat.le_add_right _ _).trans bound
 have yid : q*u+(y-q*u)=y:=by omega
 have left : j*t≤(y-q*u)*s := by
   calc
    _≤ y*s-q*u*s := by omega
    _=(y-q*u)*s := (Nat.sub_mul _ _ _).symm
 have bk : k<y-q*u+1:=by
   change (j*t+(s-1))/s<y-q*u+1
   apply (Nat.div_lt_iff_lt_mul sp).mpr
   rw [Nat.add_mul,Nat.one_mul]
   omega
 exact ⟨by omega,de,Nat.mod_lt _ vp⟩

/-- The paper's one full mixed bank, the actual smaller end bank, and
ordinary receiving rows suffice: local witnesses see all r pairs but may
be at different marked points. Old variable-period glue puts all of them
at a single original table. No prefix staircase or #133 requirement is
imposed on either local witness. With gcd-coprime density, at most
s/gcd(s,t) senders are ever needed in one connected block. -/
theorem u2_the_true_original_unrounded_mixed_format_is_covered_by_only_one_repeated_full_sender_bank_one_remainder_bank_and_true_one_row_ordinary_groups_on_the_full_roster_dec27
 {a b c r x y p m s t v u:ℕ}(sp:0<s)(vp:0<v)(ratio:v*t=u*s)(pay:x*t≤y*s)
 (total:x*(m+1)+(x*p+y)*m=r)(heights:x+x*p+y+c=r):
 let q:=x/v;let j:=x%v;let k:=(j*t+(s-1))/s;let z:=y-(q*u+k)
 let nr:=fun i l:ℕ=>i*(m+1)+(i*p+l)*m
 let kr:=fun i l:ℕ=>i+i*p+l
 (0<q→M2TruePeriodGroup6592135 a b r (kr v u) (nr v u)) →
 (0<nr j k→M2TruePeriodGroup6592135 a b r (kr j k) (nr j k)) →
 (0<z→M2TruePeriodGroup6592135 a b r 1 m) → GridSpan a b c r:=by
 classical
 intro q j k z nr kr full tail one
 obtain ⟨enough,divides,_⟩:=u2_all_original_shared_rows_pay_exact_periods_and_at_most_one_genuine_tail_without_losing_any_of_the_initial_fractional_budget_dec27 sp vp ratio pay
 change q*u+k≤y at enough
 change q*v+j=x at divides
 have yid:q*u+k+z=y:=by dsimp[z];omega
 let W:Fin ((q+z)+1)→ℕ:=Fin.cons (nr j k) (Fin.addCases (fun _:Fin q=>nr v u) (fun _:Fin z=>m))
 let K:Fin ((q+z)+1)→ℕ:=Fin.cons (kr j k) (Fin.addCases (fun _:Fin q=>kr v u) (fun _:Fin z=>1))
 have wsum:(∑i,W i)=r:=by
   rw [Fin.sum_univ_succ,Fin.sum_univ_add]
   simp only [W,Fin.cons_zero,Fin.cons_succ,Fin.addCases_left,Fin.addCases_right,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
   calc
    _=(q*v+j)*(m+1)+((q*v+j)*p+(q*u+k+z))*m:=by dsimp[nr];ring
    _=r:=by rw [divides,yid,total]
 have ksum:(∑i,K i)+c=r:=by
   rw [Fin.sum_univ_succ,Fin.sum_univ_add]
   simp only [K,Fin.cons_zero,Fin.cons_succ,Fin.addCases_left,Fin.addCases_right,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
   calc
    _=(q*v+j)+(q*v+j)*p+(q*u+k+z)+c:=by dsimp[kr];ring
    _=r:=by rw [divides,yid,heights]
 have localBank(i:Fin ((q+z)+1)):M2TruePeriodGroup6592135 a b r (K i) (W i):=by
   cases i using Fin.cases with
   | zero =>
     change M2TruePeriodGroup6592135 a b r (kr j k) (nr j k)
     by_cases nz:0<nr j k
     · exact tail nz
     · rw[Nat.eq_zero_of_not_pos nz];exact m2_true_empty_period6592135 _ _ _ _
   | succ i =>
     induction i using Fin.addCases with
     | left i => simpa only [K,W,Fin.cons_succ,Fin.addCases_left] using full (Nat.zero_lt_of_lt i.isLt)
     | right i => simpa only [K,W,Fin.cons_succ,Fin.addCases_right] using one (Nat.zero_lt_of_lt i.isLt)
 choose e G xx yy valid using localBank
 exact grid_of_gale_variable_period1225 W K wsum ksum e G (fun i=>⟨xx i,yy i,valid i⟩)
end
end RectangularH3.Gale
