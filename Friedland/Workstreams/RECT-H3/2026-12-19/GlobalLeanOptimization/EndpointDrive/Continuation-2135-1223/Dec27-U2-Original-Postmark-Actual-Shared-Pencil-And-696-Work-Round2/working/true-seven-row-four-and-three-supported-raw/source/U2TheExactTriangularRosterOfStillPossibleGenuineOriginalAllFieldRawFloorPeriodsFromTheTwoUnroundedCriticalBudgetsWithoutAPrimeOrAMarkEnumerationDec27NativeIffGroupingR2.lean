import U2TheMarkedRawFieldDensityAtEveryNativeCriticalShapeNeedsNoScopeOrGenericMarkOrPrepaidPeriodSupplyDec26R5
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale
/-- A rectangular density check with at most ceil(kE/d)-ceil(kr/h)+1 entries.
These are necessary shapes, never evidence that a physical raw hit exists. -/
def u2_original_remaining_raw_widths_at_each_denom_dec27 (r h E d k:ℕ):List ℕ:=
 let lo:=(k*r-1)/h+1
 let hi:=min r (k*E/d)
 List.range' lo (hi+1-lo)
def u2_all_native_raw_shapes_total_before_field_and_original_marks_dec27 (r h E d:ℕ):ℕ:=
 ((List.range h).map fun j=>(u2_original_remaining_raw_widths_at_each_denom_dec27 r h E d (j+1)).length).sum
def u2_all_native_raw_nonempty_denom_count_before_field_and_original_marks_dec27 (r h E d:ℕ):ℕ:=
 ((List.range h).filter fun j=>!(u2_original_remaining_raw_widths_at_each_denom_dec27 r h E d (j+1)).isEmpty).length
theorem u2_every_candidate_original_width_in_one_actual_row_is_exactly_the_true_integer_paid_interval_dec27
 {r h E d k P:ℕ}(hp:0<h)(dp:0<d)(rp:0<r)(kp:0<k):
 P∈u2_original_remaining_raw_widths_at_each_denom_dec27 r h E d k ↔ P≤r ∧ P*d≤k*E ∧ k*r≤P*h:=by
 let lo:=(k*r-1)/h+1
 let hi:=min r (k*E/d)
 have kr:0<k*r:=Nat.mul_pos kp rp
 have lower:lo≤P ↔ k*r≤P*h:=by
  change (k*r-1)/h+1≤P ↔ _
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hp]
  omega
 have upper:P≤hi ↔ P≤r ∧ P*d≤k*E:=by
  change P≤min r (k*E/d) ↔ _
  rw [le_min_iff,Nat.le_div_iff_mul_le dp]
 change P∈List.range' lo (hi+1-lo) ↔ _
 rw [List.mem_range'_1]
 constructor
 · rintro ⟨l,h⟩
   have hi':P≤hi:=by omega
   exact ⟨(upper.mp hi').1,(upper.mp hi').2,lower.mp l⟩
 · rintro ⟨pr,pd,pp⟩
   have hi':P≤hi:=upper.mpr ⟨pr,pd⟩
   have lo':lo≤P:=lower.mpr pp
   exact ⟨lo',by omega⟩
/-- The complete original array over K, its marked K-points and its weighted
injectivity are still required. This discards only provably unpayable sizes. -/
theorem u2_every_actual_original_ground_field_raw_period_is_preserved_in_the_certified_short_integer_list_before_prime_testing_or_any_choice_of_its_legitimate_raw_marks_dec27
 {K:Type*}[Field K]{a b c k t d:ℕ}
 (st:Strict a b c)(ex:deficit a b c=L a b+d)(dp:0<d)
 (rp:0<expected a b c)(hp:c<expected a b c)(kp:0<k)
 (pay:k*expected a b c≤t*(expected a b c-c))
 (e:Fin t↪Fin (expected a b c))(G:Fin k→Fin t→K)
 (x:Fin (expected a b c)→Fin a→K)(y:Fin (expected a b c)→Fin b→K)
 (raw:RawFieldDirect2135 e G x y):
 k≤expected a b c-c ∧ t∈u2_original_remaining_raw_widths_at_each_denom_dec27
 (expected a b c) (expected a b c-c) (deficit a b c) d k:=by
 have tr:t≤expected a b c:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
 have bound:=pay.trans (Nat.mul_le_mul_right (expected a b c-c) tr)
 rw [Nat.mul_comm (expected a b c) (expected a b c-c)] at bound
 exact ⟨Nat.le_of_mul_le_mul_right bound rp,(u2_every_candidate_original_width_in_one_actual_row_is_exactly_the_true_integer_paid_interval_dec27 (by omega) dp rp kp).mpr
   ⟨tr,u2_every_actual_unrestricted_original_raw_Gale_period_over_any_field_has_the_same_required_unrounded_excess_density_at_critical_rank_dec26 st ex e G x y raw,pay⟩⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem u2_the_two_native_remaining_true_integer_shape_counts_are_exactly_sixtyfour_and_sixhundred_twentyeight_with_fiftyone_and_threehundred_occupied_denominators_dec27 :
 u2_all_native_raw_shapes_total_before_field_and_original_marks_dec27 696 66 74 7=64 ∧
 u2_all_native_raw_nonempty_denom_count_before_field_and_original_marks_dec27 696 66 74 7=51 ∧
 u2_all_native_raw_shapes_total_before_field_and_original_marks_dec27 4103 362 363 32=628 ∧
 u2_all_native_raw_nonempty_denom_count_before_field_and_original_marks_dec27 4103 362 363 32=300:=by decide +kernel
end RectangularH3.Backwards107.YearEnd
