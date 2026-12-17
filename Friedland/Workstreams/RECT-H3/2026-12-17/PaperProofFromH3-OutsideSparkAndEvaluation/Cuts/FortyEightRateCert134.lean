import FortyEightEpsilon134
import Mathlib.Data.Rat.Cast.Order

/-! The exact checker certificate and its soundness. The six-decimal
integer vectors are rigorously compared to the corresponding original
rational bounds before the epsilon test. -/
namespace RectangularH3.FortyEight
noncomputable section

def RateInequalities134 {K : Type*} [Field K] [LinearOrder K] (n : ℕ)
    (eps rho pi T cost right : K) : Prop :=
  0 < n ∧ 0 < eps ∧ eps < 1 ∧ 0 < rho ∧ 0 < pi ∧ 0 < T ∧
  0 ≤ cost ∧ 0 ≤ right ∧ cost < eps*T ∧ rho*(right/(1-cost/(eps*T)))^n < (1-eps)*pi*T

instance {K : Type*} [Field K] [LinearOrder K] (n : ℕ) (eps rho pi T cost right : K) :
    Decidable (RateInequalities134 n eps rho pi T cost right) := by
  unfold RateInequalities134
  infer_instance

theorem real_rates_of_rat134 {n : ℕ} {eps rho pi T cost right : ℚ}
    (h : RateInequalities134 n eps rho pi T cost right) :
    RateInequalities134 (K := ℝ) n eps rho pi T cost right := by
  obtain ⟨hn,he0,he1,hr,hpi,hT,hA,hU,hstrict,hPow⟩ := h
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast he0
  · exact_mod_cast he1
  · exact_mod_cast hr
  · exact_mod_cast hpi
  · exact_mod_cast hT
  · exact_mod_cast hA
  · exact_mod_cast hU
  · exact_mod_cast hstrict
  · exact_mod_cast hPow

structure NatFrac134 where
  num : ℕ
  den : ℕ

def NatFrac134.val (x : NatFrac134) : ℝ := (x.num : ℝ) / x.den

structure MixedRow134 where
  n : ℕ
  eps : ℚ
  rho : NatFrac134
  pi : NatFrac134
  T : NatFrac134
  cost : NatFrac134
  right : NatFrac134
  rhoU : ℕ
  piL : ℕ
  TL : ℕ
  costU : ℕ
  rightU : ℕ

def rateDen134 : ℕ := 100000

def roundedQ134 (m : ℕ) : ℚ := (m : ℚ)/rateDen134

def roundLow134 (m : ℕ) (x : NatFrac134) : Prop :=
  0 < x.den ∧ m*x.den ≤ x.num*rateDen134
def roundHigh134 (x : NatFrac134) (m : ℕ) : Prop :=
  0 < x.den ∧ x.num*rateDen134 ≤ m*x.den

instance (m : ℕ) (x : NatFrac134) : Decidable (roundLow134 m x) := by
  unfold roundLow134
  infer_instance

instance (m : ℕ) (x : NatFrac134) : Decidable (roundHigh134 x m) := by
  unfold roundHigh134
  infer_instance

theorem roundLow_sound134 {m : ℕ} {x : NatFrac134} (h : roundLow134 m x) :
    (roundedQ134 m : ℝ) ≤ x.val := by
  have hD : 0 < (rateDen134 : ℝ) := by norm_num [rateDen134]
  have hx : 0 < (x.den : ℝ) := Nat.cast_pos.mpr h.1
  simp only [roundedQ134,Rat.cast_div,Rat.cast_natCast,NatFrac134.val]
  exact (div_le_div_iff₀ hD hx).mpr (by exact_mod_cast h.2)

theorem roundHigh_sound134 {m : ℕ} {x : NatFrac134} (h : roundHigh134 x m) :
    x.val ≤ (roundedQ134 m : ℝ) := by
  have hD : 0 < (rateDen134 : ℝ) := by norm_num [rateDen134]
  have hx : 0 < (x.den : ℝ) := Nat.cast_pos.mpr h.1
  simp only [roundedQ134,Rat.cast_div,Rat.cast_natCast,NatFrac134.val]
  exact (div_le_div_iff₀ hx hD).mpr (by exact_mod_cast h.2)

def MixedRow134.OK (c : MixedRow134) : Prop :=
  roundHigh134 c.rho c.rhoU ∧ roundLow134 c.piL c.pi ∧ roundLow134 c.TL c.T ∧
  roundHigh134 c.cost c.costU ∧ roundHigh134 c.right c.rightU ∧
  RateInequalities134 c.n c.eps (roundedQ134 c.rhoU) (roundedQ134 c.piL) (roundedQ134 c.TL)
    (roundedQ134 c.costU) (roundedQ134 c.rightU)

instance (c : MixedRow134) : Decidable c.OK := by
  unfold MixedRow134.OK
  infer_instance

def MixedRow134.check (c : MixedRow134) : Bool := decide c.OK

theorem mixedRow_all_sound134 {R : List MixedRow134} (h : R.all MixedRow134.check = true)
    (c : MixedRow134) (hc : c ∈ R) : c.OK :=
  of_decide_eq_true ((List.all_eq_true.mp h) c hc)

/-- The box payload cannot exclude anything unless its exact original
bounds really hold. The widened rates are compared by their exact
integer cross products; neither rounding nor the root is trusted. -/
theorem mixedRow_excludes134 {R : MixedRow134} (hR : R.OK) {scale rho pi T cost right : ℝ}
    (hs : 0 < scale)
    (hrho : rho ≤ R.rho.val*scale) (hpi : R.pi.val ≤ pi)
    (hT : R.T.val*scale ≤ T) (hcost : cost ≤ R.cost.val*scale) (hright : right ≤ R.right.val) :
    ¬ MixedNecessary134 R.n rho pi T cost right := by
  obtain ⟨hr1,hp1,ht1,hc1,hu1,h⟩ := hR
  obtain ⟨hn,he0,he1,hr,hp,ht,hc,hu,hstrict,hPow⟩ := real_rates_of_rat134 h
  exact epsilon_excludes134 hn he0 he1 hr hp ht hc hu hs hstrict hPow
    (hrho.trans (mul_le_mul_of_nonneg_right (roundHigh_sound134 hr1) hs.le))
    ((roundLow_sound134 hp1).trans hpi)
    ((mul_le_mul_of_nonneg_right (roundLow_sound134 ht1) hs.le).trans hT)
    (hcost.trans (mul_le_mul_of_nonneg_right (roundHigh_sound134 hc1) hs.le))
    (hright.trans (roundHigh_sound134 hu1))

#print axioms real_rates_of_rat134
#print axioms mixedRow_all_sound134
#print axioms mixedRow_excludes134
end
end RectangularH3.FortyEight
