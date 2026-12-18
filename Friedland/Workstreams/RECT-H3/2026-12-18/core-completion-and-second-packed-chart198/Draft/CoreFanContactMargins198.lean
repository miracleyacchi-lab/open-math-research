import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform strict margins in CORE_FANS §2, prior to the actual contact
argument. The proof checks no individual large formats. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_contact_margins198 {a b L E Q U k u : ℝ}
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hL : L=a+b-2)
    (hk : 5≤k) (hK : k≤10)
    (hE : E<(k-1)*(b-k)) (hq : Q+2+max 0 (U-1)≤k)
    (hul : (189/100:ℝ)≤u) (huh : u≤7)
    (hup : 0<U) (huU : U≤1009/1000) :
    E≤(k+1)*(b-1) ∧ Q+1+max U (1/u)≤k ∧
    Q+1+1/u < k*(b-2*k+2)/(b-k+1) ∧
    (a+k-3)*(u^2-1)/L < u/U-1 := by
  have hBp : 0<b-k+1 := by linarith
  have hLp : 0<L := by linarith
  have hup' : 0<u := by linarith
  have hr : 1/u≤100/189 := by
    apply (div_le_iff₀ hup').2
    linarith
  have hm0 := le_max_left 0 (U-1)
  have hmU := le_max_right 0 (U-1)
  have hkk : k*(k-1)≤90 := by
    exact (mul_le_mul hK (show k-1≤9 by linarith) (by linarith)
      (by norm_num : (0:ℝ)≤10)).trans_eq (by norm_num)
  have hloss : k*(k-1)/(b-k+1)≤90/591 := by
    apply (div_le_iff₀ hBp).2
    linarith
  have heq : k*(b-2*k+2)/(b-k+1)=k-k*(k-1)/(b-k+1) := by
    field_simp [ne_of_gt hBp]
    ring
  have hfirst : (k-1)*(b-k) ≤ (k+1)*(b-1) := by
    nlinarith only [mul_nonneg (show 0≤k-1 by linarith) (show 0≤k-1 by linarith),hb,hk]
  have hsecond : Q+1+max U (1/u)≤k := by
    by_cases h : U≤1/u
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (le_of_not_ge h)]; linarith
  have hthird : Q+1+1/u < k*(b-2*k+2)/(b-k+1) := by rw [heq]; linarith
  have hFourthUpper : (a+k-3)*(u^2-1)/L < (97/100:ℝ)*(u-1) := by
    have h1 : 0<u-1 := by linarith
    have h2 : (a+k-3)*(u+1)≤248 := by
      exact (mul_le_mul (show a+k-3≤31 by linarith) (show u+1≤8 by linarith)
        (by linarith) (by norm_num : (0:ℝ)≤31)).trans_eq (by norm_num)
    have h3 : (a+k-3)*(u+1)<(97/100:ℝ)*L := by linarith
    have h4 := mul_lt_mul_of_pos_right h3 h1
    apply (div_lt_iff₀ hLp).2
    nlinarith only [h4]
  have hFourthLower : (97/100:ℝ)*(u-1)≤u/U-1 := by
    apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hup).2
    have hpos : 0≤(97/100:ℝ)*(u-1)+1 := by linarith
    have hh := mul_le_mul_of_nonneg_left huU hpos
    linarith
  exact ⟨hE.le.trans hfirst,hsecond,hthird,hFourthUpper.trans_le hFourthLower⟩

#print axioms coreFan_contact_margins198
end RectangularH3.FortyEight.SmallWide
