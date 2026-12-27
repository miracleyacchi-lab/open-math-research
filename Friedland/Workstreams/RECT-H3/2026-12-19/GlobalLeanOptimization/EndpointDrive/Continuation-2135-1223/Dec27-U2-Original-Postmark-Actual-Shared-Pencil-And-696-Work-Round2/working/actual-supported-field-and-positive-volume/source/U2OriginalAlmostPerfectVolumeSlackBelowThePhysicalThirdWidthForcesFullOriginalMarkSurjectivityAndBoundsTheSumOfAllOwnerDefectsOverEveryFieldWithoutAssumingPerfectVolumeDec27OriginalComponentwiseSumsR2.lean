import U2TheGenuineRawDensityGapMeasuresTheTotalOfEveryOwnerExcessAndTheMarkedGlobalDefectOverAllFieldsDec26
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators
noncomputable section
/-- Two exact density inequalities, no independent full-rank assumption.
The genuine ambient defect u must be zero even for positive unrounded
slack g, while total individual excess S may use at most g. -/
theorem u2_the_two_original_density_inequalities_force_zero_common_mark_defect_once_the_unrounded_slack_is_less_than_the_ambient_third_axis_dec27
 {k h r t d E u S g:ℕ}(kp:0<k)(kh:k≤h)(kt:k≤t)(paid:k*r≤t*h)
 (density:t*d+(t-k)*u+S≤k*E)(balance:h*E=r*d+g)(narrow:g+h<r):
 u=0 ∧ S≤g:=by
 have hp:0<h:=by omega
 have ktd:t-k+k=t:=Nat.sub_add_cancel kt
 have zero:u=0:=by
  by_contra nz
  have du:t-k≤(t-k)*u:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (t-k) (show 1≤u by omega)
  have sell:t*(d+1)≤k*(E+1):=by nlinarith only [density,du,ktd,Nat.zero_le S]
  have pay:=Nat.mul_le_mul_right (d+1) paid
  have bound:=Nat.mul_le_mul_left h sell
  have compare:k*(r*(d+1))≤k*(h*(E+1)):=by nlinarith only [pay,bound]
  have bad:=Nat.le_of_mul_le_mul_left compare kp
  nlinarith only [bad,balance,narrow]
 have density':t*d+S≤k*E:=by omega
 have up:=Nat.mul_le_mul_left h density'
 have lo:=Nat.mul_le_mul_right d paid
 have bank:=congrArg (fun z:ℕ=>k*z) balance
 change k*(h*E)=k*(r*d+g) at bank
 have total:h*S≤k*g:=by nlinarith only [up,lo,bank]
 have bound:=total.trans (Nat.mul_le_mul_right g kh)
 rw [Nat.mul_comm h S,Nat.mul_comm h g] at bound
 exact ⟨zero,Nat.le_of_mul_le_mul_right bound hp⟩

/-- Applies to the real physical raw period at arbitrary positive-characteristic
or complex field and to *its actual r markings*. A nonempty equal-density
list or a generic replacement for the true marks is not supplied. -/
theorem u2_every_feasible_original_raw_gale_support_at_nearly_perfect_positive_or_zero_volume_slack_below_the_third_width_has_surjective_actual_mark_evaluation_and_only_that_many_excess_polar_dimensions_dec27
 {K:Type*}[Field K]{a b c k t d g:ℕ}
 (st:Strict a b c)(ex:deficit a b c=L a b+d)(small:g<c)
 (vol:expected a b c*(L a b+c)=a*b*c+g)(cr:c≤expected a b c)(kp:0<k)
 (pay:k*expected a b c≤t*(expected a b c-c))
 (e:Fin t↪Fin (expected a b c))(G:Fin k→Fin t→K)
 (x:Fin (expected a b c)→Fin a→K)(y:Fin (expected a b c)→Fin b→K)
 (raw:RawFieldDirect2135 e G x y):
 Function.Surjective (allmarks x y) ∧ finrank K (full x y)=deficit a b c ∧
 (∑i:Fin t,(finrank K (both x y (e i))-d))≤g:=by
 classical
 let r:=expected a b c
 let E:=deficit a b c
 let A:=finrank K (full x y)
 let h:=r-c
 let u:=A-E
 have rp:0<r:=by change c≤r at cr;omega
 have tr:t≤r:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
 have hr:h≤r:=Nat.sub_le _ _
 have ch:h+c=r:=Nat.sub_add_cancel cr
 change k*r≤t*h at pay
 have kt:k≤t:=Nat.le_of_mul_le_mul_right (pay.trans (Nat.mul_le_mul_left t hr)) rp
 have kh:k≤h:=by
  apply Nat.le_of_mul_le_mul_right (c:=r) _ rp
  calc k*r≤t*h:=pay
       _≤r*h:=Nat.mul_le_mul_right h tr
       _=h*r:=Nat.mul_comm _ _
 have dens:=u2_every_true_original_raw_gale_period_bounds_the_total_extra_owner_dimensions_and_the_shared_mark_annihilator_defect_over_any_field_dec26 st ex e G x y raw kt
 let S:=∑i:Fin t,(finrank K (both x y (e i))-(d+u))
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
 obtain ⟨first,se⟩:=u2_the_two_original_density_inequalities_force_zero_common_mark_defect_once_the_unrounded_slack_is_less_than_the_ambient_third_axis_dec27 kp kh kt pay dens balance (by omega)
 have rank:=(allmarks x y).finrank_range_add_finrank_ker
 have base:finrank K (Bank K a b)=a*b:=by
  rw [show finrank K (Bank K a b)=∑ _i:Fin b,finrank K (Fin a→K) from Module.finrank_pi_fintype K]
  simp [mul_comm]
 have bound:=Submodule.finrank_le (range (allmarks x y))
 have card:finrank K (Fin (expected a b c)→K)=r:=by simp [r]
 rw [card] at bound
 change finrank K (range (allmarks x y))+A=finrank K (Bank K a b) at rank
 rw [base] at rank
 have same:A=E:=by dsimp [u] at first;omega
 have onto:range (allmarks x y)=⊤:=Submodule.eq_top_of_finrank_eq (by rw [card];omega)
 refine ⟨LinearMap.range_eq_top.mp onto,same,?_⟩
 simpa only [S,first,Nat.add_zero] using se
end
end RectangularH3.Backwards107.YearEnd
