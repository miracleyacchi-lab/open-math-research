import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Epsilon test in FORTYEIGHT §4, with the actual positive nth-root
chosen in the reals. The normalized numerical comparisons are the input;
the strict contradiction is not inferred from numerical sampling. -/
namespace RectangularH3.FortyEight
noncomputable section

def MixedNecessary134 (n : ℕ) (rho pi T cost right : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d^n*rho < pi*T →
    d*(1-pi*cost/(pi*T-d^n*rho)) ≤ right

theorem epsilon_excludes134 {n : ℕ} {eps rho0 pi0 T0 A0 U0 scale rho pi T cost right : ℝ}
    (hn : 0 < n) (heps : 0 < eps) (heps1 : eps < 1)
    (hRho0 : 0 < rho0) (hPi0 : 0 < pi0) (hT0 : 0 < T0)
    (hA0 : 0 ≤ A0) (hU0 : 0 ≤ U0) (hScale : 0 < scale)
    (hCostStrict : A0 < eps*T0)
    (hRate : rho0*(U0/(1-A0/(eps*T0)))^n < (1-eps)*pi0*T0)
    (hRho : rho ≤ rho0*scale) (hPi : pi0 ≤ pi)
    (hT : T0*scale ≤ T) (hCost : cost ≤ A0*scale) (hRight : right ≤ U0) :
    ¬ MixedNecessary134 n rho pi T cost right := by
  intro hNecessary
  let base : ℝ := (1-eps)*pi0*T0/rho0
  let d : ℝ := base ^ ((n : ℝ)⁻¹)
  have hOne : 0 < 1-eps := sub_pos.mpr heps1
  have hBase : 0 < base := by
    exact div_pos (mul_pos (mul_pos hOne hPi0) hT0) hRho0
  have hd : 0 < d := Real.rpow_pos_of_pos hBase _
  have hdPow : d^n = base := Real.rpow_inv_natCast_pow hBase.le hn.ne'
  have hpi : 0 < pi := hPi0.trans_le hPi
  have hDpow : d^n*rho ≤ (1-eps)*pi*T0*scale := by
    calc
      _ ≤ d^n*(rho0*scale) := mul_le_mul_of_nonneg_left hRho (pow_nonneg hd.le n)
      _ = (1-eps)*pi0*T0*scale := by
        rw [hdPow]
        dsimp only [base]
        rw [← mul_assoc,div_mul_cancel₀ _ hRho0.ne']
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPi hOne.le) hT0.le) hScale.le
  have hFloor : eps*pi*T0*scale ≤ pi*T-d^n*rho := by
    calc
      _ = pi*(T0*scale)-(1-eps)*pi*T0*scale := by ring
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hT hpi.le) hDpow
  have hFpos : 0 < eps*pi*T0*scale := by positivity
  have hDen : 0 < pi*T-d^n*rho := hFpos.trans_le hFloor
  have hRatio : pi*cost/(pi*T-d^n*rho) ≤ A0/(eps*T0) := by
    calc
      _ ≤ (pi*(A0*scale))/(pi*T-d^n*rho) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCost hpi.le) hDen.le
      _ ≤ (pi*(A0*scale))/(eps*pi*T0*scale) :=
        div_le_div_of_nonneg_left (mul_nonneg hpi.le (mul_nonneg hA0 hScale.le)) hFpos hFloor
      _ = _ := by
        field_simp [heps.ne',hpi.ne',hT0.ne',hScale.ne']
  have hbr : 0 < 1-A0/(eps*T0) := sub_pos.mpr
    ((div_lt_iff₀ (mul_pos heps hT0)).mpr (by simpa only [one_mul] using hCostStrict))
  have hroot : U0/(1-A0/(eps*T0)) < d := by
    apply (pow_lt_pow_iff_left₀ (div_nonneg hU0 hbr.le) hd.le hn.ne').mp
    rw [hdPow]
    exact (lt_div_iff₀ hRho0).mpr (by simpa only [mul_comm] using hRate)
  have hStrict : U0 < d*(1-A0/(eps*T0)) := (div_lt_iff₀ hbr).mp hroot
  have hBad := hNecessary d hd (sub_pos.mp hDen)
  exact (not_lt_of_ge hBad) (hRight.trans_lt (hStrict.trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hRatio 1) hd.le)))

#print axioms epsilon_excludes134
end
end RectangularH3.FortyEight
