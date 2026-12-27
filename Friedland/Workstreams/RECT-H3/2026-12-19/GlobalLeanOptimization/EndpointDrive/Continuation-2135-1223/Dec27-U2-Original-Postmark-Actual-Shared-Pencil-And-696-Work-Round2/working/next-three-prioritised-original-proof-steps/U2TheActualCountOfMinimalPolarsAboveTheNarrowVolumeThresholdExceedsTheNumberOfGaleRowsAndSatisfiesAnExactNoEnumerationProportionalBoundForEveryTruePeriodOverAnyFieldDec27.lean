import U2OriginalAlmostPerfectVolumeSlackBelowThePhysicalThirdWidthForcesFullOriginalMarkSurjectivityAndBoundsTheSumOfAllOwnerDefectsOverEveryFieldWithoutAssumingPerfectVolumeDec27
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators Classical
noncomputable section
/-- Counting the true *individual* deficient/dense polar spaces rather than
just the ambient rank. At any original raw period let C be its number
of polar spaces having the smallest allowed dimension d. Then, when g<c,
 h C >= k(r-g), in particular C>k.  No primality guess, no genericity of
the r real marked entries, and no finite list of test widths are involved. -/
theorem u2_true_arbitrary_field_nearly_zero_excess_volume_at_the_genuine_rank_has_strictly_more_minimal_owner_polars_than_gale_rows_and_their_count_pays_the_full_native_proportional_lower_bound_dec27
 {K:Type*}[Field K]{a b c k p d g:ℕ}
 (st:Strict a b c)(ex:deficit a b c=L a b+d)(small:g<c)
 (vol:expected a b c*(L a b+c)=a*b*c+g)(cr:c≤expected a b c)(kp:0<k)
 (pay:k*expected a b c≤p*(expected a b c-c))
 (e:Fin p↪Fin (expected a b c))(G:Fin k→Fin p→K)
 (x:Fin (expected a b c)→Fin a→K)(y:Fin (expected a b c)→Fin b→K)
 (raw:RawFieldDirect2135 e G x y):
 let C:=(Finset.univ.filter (fun i:Fin p=>finrank K (both x y (e i))=d)).card
 k<C ∧ k*(expected a b c-g)≤(expected a b c-c)*C:=by
 classical
 intro C
 let r:=expected a b c;let E:=deficit a b c;let h:=r-c
 have fullRank:finrank K (full x y)=E:=(u2_every_feasible_original_raw_gale_support_at_nearly_perfect_positive_or_zero_volume_slack_below_the_third_width_has_surjective_actual_mark_evaluation_and_only_that_many_excess_polar_dimensions_dec27 st ex small vol cr kp pay e G x y raw).2.1
 let δ(i:Fin p):=finrank K (both x y (e i))
 have low(i:Fin p):d≤δ i:=by
  have side:=each_actual_marked_raw_owner_costs_at_most_the_true_seam_inside_the_actual_global_rank_annihilator_dec26 (K:=K) (by have:=st.first;omega) (by have:=st.first;have:=st.ordered₁;omega) x y (e i)
  change finrank K (full x y)≤δ i+L a b at side
  change E=L a b+d at ex;omega
 have budget:=true_raw_original_field_imposes_its_actual_summed_owner_dimensions_inside_the_same_global_mark_annihilator_dec26 e G x y raw
 change (∑i,δ i)≤k*finrank K (full x y) at budget
 rw[fullRank] at budget
 have count:p*(d+1)≤(∑i,δ i)+C:=by
  have lit(i:Fin p):d+1≤δ i+(if δ i=d then 1 else 0):=by have:=low i;split <;>omega
  calc
   _=∑_i:Fin p,(d+1):=by simp
   _≤∑i:Fin p,(δ i+(if δ i=d then 1 else 0)):=Finset.sum_le_sum (fun i _=>lit i)
   _=_:=by rw[Finset.sum_add_distrib,Finset.sum_boole];rfl
 have mass:r+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
 have ch:h+c=r:=Nat.sub_add_cancel cr
 have phase:h*E=r*d+g:=by
  change r*(L a b+c)=a*b*c+g at vol
  change E=L a b+d at ex
  have v1:=congrArg (fun n:ℕ=>n*c) mass
  have v2:=congrArg (fun n:ℕ=>n*E) ch
  have v3:=congrArg (fun n:ℕ=>n*r) ex
  change (r+E)*c=a*b*c at v1;change (h+c)*E=r*E at v2;change E*r=(L a b+d)*r at v3
  nlinarith only [vol,v1,v2,v3]
 have nr:r-g+g=r:=Nat.sub_add_cancel (small.le.trans cr)
 change k*r≤p*h at pay
 have a1:=Nat.mul_le_mul_left h (count.trans (Nat.add_le_add_right budget C))
 have a2:=Nat.mul_le_mul_right (d+1) pay
 have a3:=congrArg (fun n:ℕ=>k*n) phase
 have a4:=congrArg (fun n:ℕ=>k*n) nr
 change k*(h*E)=k*(r*d+g) at a3
 change k*(r-g+g)=k*r at a4
 have lower:k*(r-g)≤h*C:=by nlinarith only [a1,a2,a3,a4]
 refine ⟨?_,lower⟩
 by_contra! no
 have other:=Nat.mul_le_mul_left h no
 have strict:=Nat.mul_lt_mul_of_pos_left (show h<r-g by omega) kp
 nlinarith only [strict,lower,other]
end
end RectangularH3.Backwards107.YearEnd
