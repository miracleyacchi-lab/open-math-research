import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
namespace RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
open scoped BigOperators
noncomputable section
def realAnchorFill {K I J:Type}[Field K][Fintype J][DecidableEq I](g:J→I)(z:J→K):I⊕J→K:=
 Sum.elim (fun i=>-(∑j:J,if g j=i then z j else 0)) z
/-- The original positive grouped row is zero if and only if its real
anchor is determined by the other marks of exactly that group. -/
theorem original_group_sums_iff_all_real_anchors_are_uniquely_determined
 {K I J:Type}[Field K][Fintype J][DecidableEq I](g:J→I)(w:I⊕J→K):
 (∀i,w (.inl i)+(∑j:J,if g j=i then w (.inr j) else 0)=0) ↔
 w=realAnchorFill g (fun j=>w (.inr j)):=by
 constructor
 · intro h
   funext t
   rcases t with i|j
   · exact eq_neg_of_add_eq_zero_left (h i)
   · rfl
 · intro h i
   have a:=congrFun h (.inl i)
   change w (.inl i)=-(∑j:J,if g j=i then w (.inr j) else 0) at a
   rw [a,neg_add_cancel]
/-- All coefficients of the next REAL marked row, after solving the
grouped owner row once per leaf, act on |J|, not |I|+|J|, scalar unknowns.
This identity uses the same physical indices when a leaf has any size. -/
theorem actual_marked_row_after_every_true_group_anchor_is_eliminated
 {K I J:Type}[Field K][Fintype I][Fintype J][DecidableEq I](g:J→I)
 (a:I→K)(b:J→K)(z:J→K):
 (∑i:I,a i*(realAnchorFill g z (.inl i)))+(∑j:J,b j*(realAnchorFill g z (.inr j)))=
 ∑j:J,(b j-a (g j))*z j:=by
 classical
 have rearr:(∑i:I,a i*(∑j:J,if g j=i then z j else 0))=∑j:J,a (g j)*z j:=by
   simp only [Finset.mul_sum]
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro j _
   simp [mul_ite]
 simp only [realAnchorFill,Sum.elim_inl,Sum.elim_inr,mul_neg,Finset.sum_neg_distrib,rearr,sub_mul,Finset.sum_sub_distrib]
 ring
/-- The actual compressed node coefficient is the difference of the two
Y ratios in the SAME physical leaf times the corresponding X difference.
The denominator belongs to the owner t; it is not selected differently
for different projective sender directions. -/
theorem two_spoke_original_mark_t_after_normalizing_each_owner_scalar_has_one_difference_of_two_actual_original_ratios_per_free_column
 {K I J:Type}[Field K][Fintype I][Fintype J][DecidableEq I]
 (g:J→I)(Xtarget Xowner:I→K)(Yta Yoa:I→K)(Ytb Yob:J→K)(z:J→K):
 (∑i:I,((Yta i/Yoa i)*(Xtarget i-Xowner i))*realAnchorFill g z (.inl i))+
 (∑j:J,((Ytb j/Yob j)*(Xtarget (g j)-Xowner (g j)))*realAnchorFill g z (.inr j))=
 ∑j:J,((Xtarget (g j)-Xowner (g j))*(Ytb j/Yob j-Yta (g j)/Yoa (g j)))*z j:=by
 rw [actual_marked_row_after_every_true_group_anchor_is_eliminated]
 apply Finset.sum_congr rfl
 intro j _
 ring
end
end RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
