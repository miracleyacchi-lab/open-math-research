import Target
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.Gale
open scoped BigOperators
/-- A disjoint single local certificate treating x senders with m+1
owner labels and y receivers with m owner labels cannot hide its needed
width. If x>y, charging every true t-dimensional sender against the
s-dimensional quotients forces this general ceil even before geometry. -/
theorem u2_the_true_small_owner_local_block_with_more_senders_than_receivers_requires_the_lower_bound_from_the_exact_integer_quotient_surplus_dec27
 {x y m t s:ℕ}(non:0<t)(more:y<x)(budget:x*t≤y*s):
 t<s ∧ (m+1)+(2*m+1)*CeilDiv.ceilDiv t (s-t)≤x*(m+1)+y*m:=by
 have need: y*t+t≤y*s:=by
  have u:=Nat.mul_le_mul_right t (show y+1≤x by omega)
  simpa only [Nat.add_mul,Nat.one_mul] using u.trans budget
 have bigger:t<s:=by
  by_contra! opp
  have down:=Nat.mul_le_mul_left y opp
  omega
 have seg:s-t+t=s:=Nat.sub_add_cancel bigger.le
 have cost:t≤(s-t)*y:=by
  have parts:=congrArg (fun n:ℕ=>y*n) seg
  change y*(s-t+t)=y*s at parts
  nlinarith only[need,parts]
 have q:CeilDiv.ceilDiv t (s-t)≤y:=(ceilDiv_le_iff_le_mul (by omega)).mpr cost
 have left:=Nat.mul_le_mul_left (2*m+1) q
 have right:=Nat.mul_le_mul_right (m+1) (show y+1≤x by omega)
 constructor
 · exact bigger
 · nlinarith only[left,right]
/-- Positive proof that the per-group shortcut is impossible at the
actual 36/30 arrangement. It rules out ONLY a partition of the local
certificate into separate true-owner blocks. It does not rule out
equations (13)/(14) at a single global mark configuration or GridSpan. -/
theorem u2_in_the_actual_fourteen_by_fiftyfive_three_into_four_case_every_partition_individually_paying_its_original_dimension_has_at_least_one_true_group_of_seventyfour_distinct_labels_dec27
 {I:Type}[Fintype I](x y:I→ℕ)(sx:∑i,x i=36)(sy:∑i,y i=30)(pay:∀i,x i*3≤y i*4):
 ∃i:I,74≤x i*11+y i*10:=by
 by_cases gt:∃i,y i<x i
 · obtain ⟨i,more⟩:=gt
   have h:=u2_the_true_small_owner_local_block_with_more_senders_than_receivers_requires_the_lower_bound_from_the_exact_integer_quotient_surplus_dec27 (m:=10) (x:=x i) (y:=y i) (t:=3) (s:=4) (by decide) more (pay i)
   exact ⟨i,h.2⟩
 · have all(i:I):x i≤y i:=by by_contra! hi;exact gt ⟨i,hi⟩
   have b:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>all i)
   omega
end RectangularH3.Gale
