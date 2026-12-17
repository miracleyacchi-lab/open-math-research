import FortyEightTstar133
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! The two endpoint normalizations T*/a² ≥ T₀ and cost/a² ≤ A₀
in FORTYEIGHT §4. The geometric estimates H/b, N/a² and K are
hypotheses with their stated directions. -/
namespace RectangularH3.FortyEight
noncomputable section

def endpointT0134 (n : ℕ) (amin amax B C H0 N0 : ℝ) : ℝ :=
  (1-(n : ℝ)*H0*C/B)*min (B/amax^2) N0-(n : ℝ)/amin

def endpointCost0134 (n : ℕ) (amin K0 H0 : ℝ) : ℝ :=
  (n : ℝ)*K0*H0/amin^2

theorem endpoints_Tstar_lower134 {n b : ℕ} {amin a amax B C H H0 N N0 : ℝ}
    (hb : 0 < b) (hmin : 0 < amin) (hmina : amin ≤ a) (hamax : a ≤ amax)
    (hB : 0 < B) (hC : 0 ≤ C) (hN0 : 0 ≤ N0)
    (hH : H/(b : ℝ) ≤ H0) (hN : N0*a^2 ≤ N) (hNear : N ≤ a*(b : ℝ))
    (hPos : 0 < endpointT0134 n amin amax B C H0 N0) :
    endpointT0134 n amin amax B C H0 N0 * a^2 ≤ sampleTstar133 n b B C H N := by
  let alpha : ℝ := sampleRetention133 n b B C H
  let alpha0 : ℝ := 1-(n : ℝ)*H0*C/B
  let m0 : ℝ := min (B/amax^2) N0
  have ha : 0 < a := hmin.trans_le hmina
  have hA : 0 < amax := ha.trans_le hamax
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hna : 0 ≤ (n : ℝ)/amin := by positivity
  have hm0 : 0 ≤ m0 := le_min (by positivity) hN0
  have ha0 : 0 ≤ alpha0 := by
    by_contra! hn
    have hx := mul_nonpos_of_nonpos_of_nonneg hn.le hm0
    change 0 < alpha0*m0-(n : ℝ)/amin at hPos
    linarith
  have halpha : alpha0 ≤ alpha := by
    unfold alpha0 alpha sampleRetention133
    apply sub_le_sub_left
    calc
      _ = (n : ℝ)*(H/(b : ℝ))*C/B := by ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)) hC) hB.le
  have ha2 : a^2 ≤ amax^2 := pow_le_pow_left₀ ha.le hamax _
  have hN' : 0 ≤ N := (mul_nonneg hN0 (sq_nonneg a)).trans hN
  have hm : m0*a^2 ≤ min B N := by
    apply le_min
    · calc
        _ ≤ (B/amax^2)*a^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg a)
        _ ≤ (B/amax^2)*amax^2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ hA.ne')
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg a)).trans hN
  have hpos : alpha0*m0*a^2 ≤ alpha*min B N := calc
    _ = alpha0*(m0*a^2) := by ring
    _ ≤ alpha0*min B N := mul_le_mul_of_nonneg_left hm ha0
    _ ≤ _ := mul_le_mul_of_nonneg_right halpha (le_min hB.le hN')
  have hneg : ((n : ℝ)/b)*N ≤ ((n : ℝ)/amin)*a^2 := calc
    _ ≤ ((n : ℝ)/b)*(a*b) := mul_le_mul_of_nonneg_left hNear (by positivity)
    _ = (n : ℝ)*a := by field_simp [hb'.ne']
    _ ≤ _ := by
      have hr : a ≤ a^2/amin := (le_div_iff₀ hmin).mpr (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hmina ha.le)
      calc
        _ ≤ (n : ℝ)*(a^2/amin) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
        _ = _ := by ring
  change (alpha0*m0-(n : ℝ)/amin)*a^2 ≤ alpha*min B N-((n:ℝ)/b)*N
  rw [sub_mul]
  exact sub_le_sub hpos hneg

theorem endpoints_cost_upper134 {n b : ℕ} {amin a K K0 H H0 : ℝ}
    (hmin : 0 < amin) (hmina : amin ≤ a) (hK : 0 ≤ K) (hK0 : K ≤ K0)
    (hH : 0 ≤ H/(b : ℝ)) (hH0 : H/(b : ℝ) ≤ H0) :
    ((n : ℝ)/b)*K*H ≤ endpointCost0134 n amin K0 H0 * a^2 := by
  have ha2 : amin^2 ≤ a^2 := pow_le_pow_left₀ hmin.le hmina _
  have hN : 0 ≤ (n : ℝ)*K0*H0 := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hK.trans hK0)) (hH.trans hH0)
  calc
    _ = (n : ℝ)*K*(H/(b : ℝ)) := by ring
    _ ≤ (n : ℝ)*K0*H0 := mul_le_mul
      (mul_le_mul_of_nonneg_left hK0 (Nat.cast_nonneg _)) hH0 hH
      (mul_nonneg (Nat.cast_nonneg _) (hK.trans hK0))
    _ = endpointCost0134 n amin K0 H0 * amin^2 := by
      unfold endpointCost0134
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hmin.ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_left ha2 (div_nonneg hN (sq_nonneg _))

#print axioms endpoints_Tstar_lower134
#print axioms endpoints_cost_upper134
end
end RectangularH3.FortyEight
