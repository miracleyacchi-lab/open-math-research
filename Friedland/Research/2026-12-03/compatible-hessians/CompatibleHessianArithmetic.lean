import Mathlib

/-! Arithmetic consequences only. The incidence-geometric hypotheses are
not proved in this file. Offline candidate; no kernel verification yet. -/
namespace FriedlandCompatibleHessians

theorem doubled_test (j m M L w x : ℤ)
    (hmj : m ≤ j) (hML : L ≤ M)
    (hbudget : w * (M + x - w) ≤ m * (M - L)) :
    j * L + w * (x - w) ≤ M * (j - w) := by
  have h := mul_nonneg (sub_nonneg.mpr hmj) (sub_nonneg.mpr hML)
  nlinarith

theorem orbit_basic_identity (t a b c : ℤ) :
    t * (t-1) * (a+b+c-3*t) =
      (t*(t-1))*(a+b+c-3*t) := by ring

theorem basic_threshold_gain (a b c r t : ℤ) :
    (6*(r-t)+(t-1)*(a+b+c-3*t))-6*(r-1) =
      (t-1)*(a+b+c-3*t-6) := by ring

theorem doubled_threshold_gain (a b c r t : ℤ) :
    (3*(r-t)+(t-1)*(a+b+c-3*t))-3*(r-1) =
      (t-1)*(a+b+c-3*t-3) := by ring

theorem basic_threshold_increases (a b c r t : ℤ)
    (ht : 1 < t) (hd : 6 < a+b+c-3*t) :
    6*(r-1) < 6*(r-t)+(t-1)*(a+b+c-3*t) := by
  have h := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hd)
  nlinarith

theorem doubled_threshold_increases (a b c r t : ℤ)
    (ht : 1 < t) (hd : 3 < a+b+c-3*t) :
    3*(r-1) < 3*(r-t)+(t-1)*(a+b+c-3*t) := by
  have h := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hd)
  nlinarith

theorem last_step_bridge (k p T : ℕ) (hpk : p ≤ k) (hk : k ≤ T)
    (h : p < k → T ≤ p) : p = k := by
  by_contra hn
  have hp : p < k := by omega
  have ht := h hp
  omega

theorem certificate_arithmetic :
    (16*17*34 : ℕ) = 9248 ∧
    142*(16+17+34-2) = 9230 ∧
    9248-9230 = 18 ∧
    18 ≤ 19 ∧
    142*(16+17+34-2) < 16*17*34 ∧
    16*17*34 ≤ 143*(16+17+34-2) := by decide

end FriedlandCompatibleHessians
