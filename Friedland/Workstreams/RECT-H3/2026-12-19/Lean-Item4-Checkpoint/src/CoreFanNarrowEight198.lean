import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The lower endpoint 1/4 of the p=19 core is an actual strict
inequality throughout its width regime. It does not follow from h=8
alone, so the conditional critical deficit estimate is retained. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_narrow_eight198 {a b L Q U : ℝ}
    (ha : 22≤a) (ha' : a≤24) (hb : 600≤b) (hB : b<850)
    (hL : L=a+b-2)
    (hq : (⌈Q+max 0 (U-1)⌉ : ℤ)=8)
    (critical : 1<U → (a*b/3-1)/L<Q) :
    7+(1/4:ℝ)<Q*L/(b-10) := by
  have hLp : 0<L := by linarith
  have hp : 0<b-10 := by linarith
  have hQ : 7<Q := by
    by_cases hU : U≤1
    · have h := Int.ceil_lt_add_one (Q+max 0 (U-1))
      rw [hq,max_eq_left (by linarith : U-1≤0),add_zero] at h
      norm_num at h
      linarith
    · have hpos : 1<U := lt_of_not_ge hU
      have hlb : 7<(a*b/3-1)/L := by
        apply (lt_div_iff₀ hLp).2
        have hmul : 600≤(a-21)*b := by
          simpa only [one_mul] using
            mul_le_mul (show (1:ℝ)≤a-21 by linarith) hb (by norm_num : (0:ℝ)≤600)
              (by linarith)
        nlinarith only [hmul,hL,ha']
      exact hlb.trans (critical hpos)
  apply (lt_div_iff₀ hp).2
  have hpiece := mul_lt_mul_of_pos_right hQ hLp
  linarith

#print axioms coreFan_narrow_eight198
end RectangularH3.FortyEight.SmallWide
