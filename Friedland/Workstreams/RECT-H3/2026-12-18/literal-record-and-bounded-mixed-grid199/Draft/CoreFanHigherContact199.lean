import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The large-contact HIGHER §2 refinement has a direct rational
certificate. No formal differentiability or monotonicity infrastructure
is needed. The geometric inequalities from HIGHER §1 remain separate. -/
namespace RectangularH3.FortyEight.SmallWide

noncomputable def higherContactF199 (u U x y : ℝ) : ℝ :=
  (1+y)^2/y + (u-y)*(y-1/U)/((1-x)*y)

theorem higher_large_contact_le199 {u U x y : ℝ} (hu : 0<u) (hU : 0<U)
    (hx : 0≤x) (hX : x<1) (hy : 0<y) (hyu : y≤u)
    (hg : x*(u^2-1)≤u/U-1) :
    higherContactF199 u U x y ≤ (u+1)^2/u := by
  have hx' : 0<1-x := sub_pos.mpr hX
  have hmul : x*(u*y-1)≤x*(u^2-1) := by
    apply mul_le_mul_of_nonneg_left _ hx
    have h := mul_le_mul_of_nonneg_left hyu hu.le
    nlinarith
  have hnum : 0 ≤ u/U-1-x*(u*y-1) := sub_nonneg.mpr (hmul.trans hg)
  have hpos : 0 ≤ (u-y)*(u/U-1-x*(u*y-1))/(u*(1-x)*y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hyu) hnum)
      (mul_nonneg (mul_nonneg hu.le hx'.le) hy.le)
  have heq : (u+1)^2/u - higherContactF199 u U x y =
      (u-y)*(u/U-1-x*(u*y-1))/(u*(1-x)*y) := by
    unfold higherContactF199
    field_simp [hu.ne',hU.ne',hx'.ne',hy.ne']
    ring
  exact sub_nonneg.mp (heq.symm ▸ hpos)

theorem higher_contact_upper_branch199 {u x y : ℝ} (hu : 0<u) (hx : 0≤x)
    (hX : x<1) (hyu : u≤y) :
    (1+y)*((u+1)-x*(1+y))/((1-x)*y) ≤ (u+1)^2/u := by
  have hy : 0<y := hu.trans_le hyu
  have hx' : 0<1-x := sub_pos.mpr hX
  have hdiff : (u+1)-x*(1+y) ≤ (1-x)*(u+1) := by
    have h := mul_le_mul_of_nonneg_left hyu hx
    nlinarith
  calc
    _ ≤ (1+y)*((1-x)*(u+1))/((1-x)*y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by linarith))
        (mul_nonneg hx'.le hy.le)
    _ = (u+1)*(1+1/y) := by field_simp [hu.ne',hx'.ne',hy.ne'] <;> ring
    _ ≤ (u+1)*(1+1/u) := mul_le_mul_of_nonneg_left
      (add_le_add_right (one_div_le_one_div_of_le hu hyu) 1) (by linarith)
    _ = (u+1)^2/u := by field_simp [hu.ne'] <;> ring

#print axioms higher_large_contact_le199
#print axioms higher_contact_upper_branch199
end RectangularH3.FortyEight.SmallWide
