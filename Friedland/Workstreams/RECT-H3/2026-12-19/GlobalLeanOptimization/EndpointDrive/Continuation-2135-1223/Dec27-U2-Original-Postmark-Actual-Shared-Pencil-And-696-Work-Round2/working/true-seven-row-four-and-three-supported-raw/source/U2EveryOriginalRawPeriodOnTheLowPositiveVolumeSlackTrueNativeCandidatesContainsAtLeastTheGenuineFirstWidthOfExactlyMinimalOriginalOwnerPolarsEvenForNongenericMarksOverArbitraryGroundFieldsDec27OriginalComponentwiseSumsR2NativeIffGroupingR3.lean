import U2OriginalAlmostPerfectVolumeSlackBelowThePhysicalThirdWidthForcesFullOriginalMarkSurjectivityAndBoundsTheSumOfAllOwnerDefectsOverEveryFieldWithoutAssumingPerfectVolumeDec27OriginalComponentwiseSumsR2
import U2TheExactTriangularRosterOfStillPossibleGenuineOriginalAllFieldRawFloorPeriodsFromTheTwoUnroundedCriticalBudgetsWithoutAPrimeOrAMarkEnumerationDec27NativeIffGroupingR2
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators Classical
noncomputable section
/-- Uniformly checks the lower bound on the count of minimal true owner polars:
 P(d+1) - kE is a consequence of rank, and all integers in each row are kept. -/
def u2_true_raw_minimal_owner_budget_checked_on_the_entire_necessary_width_roster_dec27 (r h E d n:ℕ):Bool:=
 (List.range h).all fun j=>(u2_original_remaining_raw_widths_at_each_denom_dec27 r h E d (j+1)).all fun p=>
     decide ((j+1)*E+n≤p*(d+1))
theorem u2_at_any_true_critical_native_gale_period_a_surjective_original_rank_list_and_the_two_unrounded_budgets_force_many_individual_owners_of_the_exact_minimal_polar_dimension_dec27
 {K:Type*}[Field K]{a b c k t d n:ℕ}
 (st:Strict a b c)(ex:deficit a b c=L a b+d)(dp:0<d)(hc:c<expected a b c)(kp:0<k)
 (pay:k*expected a b c≤t*(expected a b c-c))
 (e:Fin t↪Fin (expected a b c))(G:Fin k→Fin t→K)
 (x:Fin (expected a b c)→Fin a→K)(y:Fin (expected a b c)→Fin b→K)
 (raw:RawFieldDirect2135 e G x y)
 (actual:finrank K (full x y)=deficit a b c)
 (allwidth:u2_true_raw_minimal_owner_budget_checked_on_the_entire_necessary_width_roster_dec27
   (expected a b c) (expected a b c-c) (deficit a b c) d n=true):
 n≤(Finset.univ.filter (fun i:Fin t=>finrank K (both x y (e i))=d)).card:=by
 classical
 have limits:=u2_every_actual_original_ground_field_raw_period_is_preserved_in_the_certified_short_integer_list_before_prime_testing_or_any_choice_of_its_legitimate_raw_marks_dec27 st ex dp (by omega) hc kp pay e G x y raw
 have kk:k-1+1=k:=by omega
 have inR:k-1∈List.range (expected a b c-c):=List.mem_range.mpr (by omega)
 have atRow:=List.all_eq_true.mp allwidth (k-1) inR
 rw[kk] at atRow
 have N:k*deficit a b c+n≤t*(d+1):=of_decide_eq_true (List.all_eq_true.mp atRow t limits.2)
 let δ(i:Fin t):=finrank K (both x y (e i))
 have low(i:Fin t):d≤δ i:=by
  have below:=each_actual_marked_raw_owner_costs_at_most_the_true_seam_inside_the_actual_global_rank_annihilator_dec26 (K:=K) (by have:=st.first;omega) (by have:=st.first;have:=st.ordered₁;omega) x y (e i)
  change finrank K (full x y)≤δ i+L a b at below
  omega
 have rank:=true_raw_original_field_imposes_its_actual_summed_owner_dimensions_inside_the_same_global_mark_annihilator_dec26 e G x y raw
 change (∑i,δ i)≤k*finrank K (full x y) at rank
 rw [actual] at rank
 have local'(i:Fin t):d+1≤δ i+(if δ i=d then 1 else 0):=by have:=low i;split <;>omega
 have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>local' i)
 simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Finset.sum_boole] at all
 change n≤(Finset.univ.filter (fun i:Fin t=>δ i=d)).card
 omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem u2_both_true_short_native_raw_shape_lists_pay_for_at_least_seventyfour_or_threehundredsixtythree_exactly_minimal_owner_polars_dec27 :
 u2_true_raw_minimal_owner_budget_checked_on_the_entire_necessary_width_roster_dec27 696 66 74 7 74=true ∧
 u2_true_raw_minimal_owner_budget_checked_on_the_entire_necessary_width_roster_dec27 4103 362 363 32 363=true:=by decide +kernel
end
end RectangularH3.Backwards107.YearEnd
