import U2ExactFiniteNativeDenominatorTestForAllLargeDPeriods1225
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.Gale
/-- Original p*d ≤ k*E and k*r ≤ p*h put the slope p/k between r/h and
E/d. A,B and C,D are adjacent unimodular bounding columns. A strictly
interior lattice vector decomposes into a POSITIVE integer sum of them.
Thus its physical WIDTH p is at least A+C, not just its denominator k.
All variables are arbitrary finite dimensions of an integer receiver bank. -/
theorem u2_every_original_paying_native_period_between_two_adjacent_integral_rays_costs_at_least_the_sum_of_the_original_two_widths_dec27
 {A B C D h r E d p k:ℕ}(adj:B*C=A*D+1)(lo:A*h<B*r)(hi:D*E<C*d)
 (kp:0<k)(fit:p*d≤k*E)(pay:k*r≤p*h):A+C≤p:=by
 have lft:A*k<B*p:=by
  apply Nat.lt_of_mul_lt_mul_left (a:=h)
  have small:=Nat.mul_lt_mul_of_pos_right lo kp
  have large:=Nat.mul_le_mul_left B pay
  nlinarith only[small,large]
 have rgt:D*p<C*k:=by
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  have low:=Nat.mul_le_mul_left D fit
  have big:=Nat.mul_lt_mul_of_pos_right hi kp
  nlinarith only[low,big]
 let x:=B*p-A*k;let y:=C*k-D*p
 have xp:1≤x:=by dsimp[x];omega
 have yp:1≤y:=by dsimp[y];omega
 have ex:x+A*k=B*p:=Nat.sub_add_cancel lft.le
 have ey:y+D*p=C*k:=Nat.sub_add_cancel rgt.le
 have rx:=congrArg (fun z:ℕ=>z*C) ex
 have ry:=congrArg (fun z:ℕ=>z*A) ey
 have dz:=congrArg (fun z:ℕ=>z*p) adj
 have sum:x*C+y*A=p:=by
  change (x+A*k)*C=B*p*C at rx
  change (y+D*p)*A=C*k*A at ry
  change B*C*p=(A*D+1)*p at dz
  nlinarith only[rx,ry,dz]
 have xC:C≤x*C:=by simpa only[one_mul] using Nat.mul_le_mul_right C xp
 have yA:A≤y*A:=by simpa only[one_mul] using Nat.mul_le_mul_right A yp
 omega
/-- This is an exact all-width original receiver test, not a side criterion:
if the first interior mediant pays then every width at or above it pays,
while every smaller positive width is impossible. -/
theorem u2_the_original_native_integer_period_test_at_every_width_is_equivalent_to_passing_the_first_mediant_width_when_its_two_true_costs_pay_dec27
 {w A B C D h r E d:ℕ}(dp:0<d)(ep:0<E)(rp:0<r)(bd:0<B+D)
 (adj:B*C=A*D+1)(lo:A*h<B*r)(hi:D*E<C*d)
 (fit:(A+C)*d≤(B+D)*E)(pay:(B+D)*r≤(A+C)*h):
 U2NativeWidthTest1225 w d E h r ↔ A+C≤w:=by
 constructor
 · intro h0
   obtain ⟨p,k,kp,cap,room,rank⟩:=(u2_every_paying_actual_ratio_iff_a_native_finite_width dp ep rp).mpr h0
   exact (u2_every_original_paying_native_period_between_two_adjacent_integral_rays_costs_at_least_the_sum_of_the_original_two_widths_dec27 adj lo hi kp room rank).trans cap
 · intro u
   exact (u2_every_paying_actual_ratio_iff_a_native_finite_width dp ep rp).mp ⟨A+C,B+D,bd,u,fit,pay⟩
/-- Entire width function including the first paying width, not just one
nonpay certificate at b=55 or at b=319. The 5x13 paper example is a
positive width-13 case of the very same statement. -/
theorem u2_a_single_native_period_width_frontier_has_true_minima_74_363_and_13_for_the_two_actual_candidate_kernels_and_the_illustrated_positive_paper_bank_dec27(w:ℕ):
 (U2NativeWidthTest1225 w 7 74 66 696 ↔ 74≤w) ∧
 (U2NativeWidthTest1225 w 32 363 362 4103 ↔ 363≤w) ∧
 (U2NativeWidthTest1225 w 7 23 13 42 ↔ 13≤w):=by
 refine ⟨?_,?_,?_⟩
 · apply u2_the_original_native_integer_period_test_at_every_width_is_equivalent_to_passing_the_first_mediant_width_when_its_two_true_costs_pay_dec27 (w:=w) (A:=21) (B:=2) (C:=53) (D:=5) (d:=7) (E:=74) (h:=66) (r:=696) <;> decide
 · apply u2_the_original_native_integer_period_test_at_every_width_is_equivalent_to_passing_the_first_mediant_width_when_its_two_true_costs_pay_dec27 (w:=w) (A:=34) (B:=3) (C:=329) (D:=29) (d:=32) (E:=363) (h:=362) (r:=4103) <;> decide
 · apply u2_the_original_native_integer_period_test_at_every_width_is_equivalent_to_passing_the_first_mediant_width_when_its_two_true_costs_pay_dec27 (w:=w) (A:=3) (B:=1) (C:=10) (D:=3) (d:=7) (E:=23) (h:=13) (r:=42) <;> decide
end RectangularH3.Gale
