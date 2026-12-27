import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
open scoped BigOperators
/-- Actual 2-by-2 cross minor on two original Y rows and two real columns;
the X factor uses the identical owner and target, not a chart-dependent label. -/
def origDelta {K I J:Type}[CommRing K](g:J→I)(Xt Xs:I→K)
 (Yta Ysa:I→K)(Ytb Ysb:J→K)(j:J):K:=
 (Xs (g j)-Xt (g j))*(Ysb j*Yta (g j)-Ysa (g j)*Ytb j)
/-- Only the actual owner row is rescaled. All target labels and sender
directions share the same physical column scaling. -/
theorem original_normalized_node_differences_are_exactly_the_polynomial_minor_rows_after_one_fixed_column_scaling
 {K I J:Type}[Field K][Fintype J](g:J→I)(Xt Xs:I→K)(Yta Ysa:I→K)(Ytb Ysb:J→K)(h:J→K)
 (ha:∀i,Yta i≠0)(hb:∀j,Ytb j≠0):
 (∑j:J,(Xs (g j)-Xt (g j))*(Ysb j/Ytb j-Ysa (g j)/Yta (g j))*(Ytb j*h j))=
 ∑j:J,origDelta g Xt Xs Yta Ysa Ytb Ysb j*(h j/Yta (g j)):=by
 apply Finset.sum_congr rfl
 intro j _
 unfold origDelta
 field_simp [ha (g j),hb j]
 <;> ring
/-- Cross multiplication permits computing all certified owner minor
ranks at the same integral lift before choosing the characteristic.
The equality holds even in positive characteristic and for negative entries. -/
theorem coordinatewise_mapping_the_real_beforemarked_polynomial_owner_row_retains_all_original_indices
 {A B I J:Type}[CommRing A][CommRing B](f:A→+*B)(g:J→I)
 (Xt Xs:I→A)(Yta Ysa:I→A)(Ytb Ysb:J→A)(j:J):
 f (origDelta g Xt Xs Yta Ysa Ytb Ysb j)=origDelta g (f∘Xt) (f∘Xs)
 (f∘Yta) (f∘Ysa) (f∘Ytb) (f∘Ysb) j:=by
 simp only [origDelta, map_mul,map_sub,Function.comp_apply]
end RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
