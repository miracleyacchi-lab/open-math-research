import U2TheGenuineRawDensityGapMeasuresTheTotalOfEveryOwnerExcessAndTheMarkedGlobalDefectOverAllFieldsDec26
import U2TheExactUnroundedUnrestrictedIntegerGaleCashInequalityFromTwoDensitiesAtAnyGlobalCriticalSlackDec27
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators Nat
noncomputable section
/-- True ceil-rank excess measured in volume units, bounded before any choice of marks. -/
theorem u2_the_literal_rounded_critical_volume_slack_is_strictly_below_one_whole_denominator_dec27
 {a b c g:ℕ}(st:Strict a b c)(vol:expected a b c*(L a b+c)=a*b*c+g) :
 g<L a b+c:=by
 let r:=expected a b c
 let D:=L a b+c
 have a4:=st.first
 have ab:=st.ordered₁
 have bc:=st.ordered₂
 have den:a+b+c-2=D:=by dsimp [D,L];omega
 have Dp:0<D:=by dsimp [D];omega
 have vv:r*D=a*b*c+g:=vol
 have ap:0<a:=by omega
 have bp:0<b:=by omega
 have cp:0<c:=by omega
 have pos:0<a*b*c:=Nat.mul_pos (Nat.mul_pos ap bp) cp
 have rp:0<r:=by by_contra! z;have z0:r=0:=by omega;rw [z0,Nat.zero_mul] at vv;omega
 change g<D
 by_contra! large
 have pred:r-1+1=r:=by omega
 have eq:=congrArg (fun n:ℕ=>n*D) pred
 change (r-1+1)*D=r*D at eq
 have under:a*b*c≤D*(r-1):=by nlinarith only [eq,vv,large]
 have bad:r≤r-1:=by
  change expected a b c≤_
  rw [expected,den]
  exact (ceilDiv_le_iff_le_mul Dp).mpr under
 omega

/-- The actual r marks/every original polar of the true unrestricted Gale hit
over any field. No generic-rank or surjectivity assumption, no changed chart. -/
theorem u2_every_unrestricted_original_raw_gale_witness_at_the_true_rounded_critical_rank_satisfies_the_joint_defect_and_per_owner_cash_and_in_the_upper_half_has_at_most_one_mark_defect_dec27
 {K:Type*}[Field K]{a b c k t d g:ℕ}
 (st:Strict a b c)(ex:deficit a b c=L a b+d)
 (vol:expected a b c*(L a b+c)=a*b*c+g)(cr:c≤expected a b c)(kp:0<k)
 (pay:k*expected a b c≤t*(expected a b c-c))
 (e:Fin t↪Fin (expected a b c))(G:Fin k→Fin t→K)
 (x:Fin (expected a b c)→Fin a→K)(y:Fin (expected a b c)→Fin b→K)
 (raw:RawFieldDirect2135 e G x y):
 let u:=finrank K (full x y)-deficit a b c
 let S:=∑i:Fin t,(finrank K (both x y (e i))-(d+u))
 k*(c*u)+(expected a b c-c)*S≤k*g ∧ c*u+S≤g ∧
 (L a b≤c → u≤1) ∧ (u=1 → S≤g-c):=by
 classical
 let r:=expected a b c
 let E:=deficit a b c
 let h:=r-c
 let u:=finrank K (full x y)-E
 let S:=∑i:Fin t,(finrank K (both x y (e i))-(d+u))
 change k*(c*u)+h*S≤k*g ∧ c*u+S≤g ∧ (L a b≤c → u≤1) ∧ (u=1 → S≤g-c)
 have a4:=st.first
 have ab:=st.ordered₁
 have bc:=st.ordered₂
 have cp:0<c:=by omega
 have rp:0<r:=lt_of_lt_of_le cp cr
 have tr:t≤r:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
 have hr:h≤r:=Nat.sub_le _ _
 have ch:h+c=r:=Nat.sub_add_cancel cr
 change k*r≤t*h at pay
 have kt:k≤t:=Nat.le_of_mul_le_mul_right (pay.trans (Nat.mul_le_mul_left t hr)) rp
 have bound:=pay.trans (Nat.mul_le_mul_right h tr)
 rw [Nat.mul_comm r h] at bound
 have kh:k≤h:=Nat.le_of_mul_le_mul_right bound rp
 have dens:=u2_every_true_original_raw_gale_period_bounds_the_total_extra_owner_dimensions_and_the_shared_mark_annihilator_defect_over_any_field_dec26 st ex e G x y raw kt
 change t*d+(t-k)*u+S≤k*E at dens
 have mass:r+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
 have balance:h*E=r*d+g:=by
  change r*(L a b+c)=a*b*c+g at vol
  change E=L a b+d at ex
  have v1:=congrArg (fun q:ℕ=>q*c) mass
  have v2:=congrArg (fun q:ℕ=>q*E) ch
  have v3:=congrArg (fun q:ℕ=>q*r) ex
  change (r+E)*c=a*b*c at v1
  change (h+c)*E=r*E at v2
  change E*r=(L a b+d)*r at v3
  nlinarith only [vol,v1,v2,v3]
 obtain ⟨first,pot⟩:=u2_the_two_genuine_period_budgets_pay_all_shared_and_per_owner_losses_even_without_small_volume_slack_dec27 kp kh kt pay dens balance ch
 refine ⟨first,pot,?_,?_⟩
 · intro hc
   have narrow:=u2_the_literal_rounded_critical_volume_slack_is_strictly_below_one_whole_denominator_dec27 st vol
   by_contra! large
   have ample:=Nat.mul_le_mul_left c (show 2≤u by omega)
   omega
 · rintro hu
   rw [hu,Nat.mul_one] at pot
   omega
end
end RectangularH3.Backwards107.YearEnd
