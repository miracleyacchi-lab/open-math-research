import MainOwnerParams131
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Unconditional short-width conic parameters. The two root phases
differ strictly when the auxiliary code width is less than the second
axis. The chosen quarter avoids all denominators at once. -/
namespace RectangularH3.FortyEight.FourierShort
open RectangularH3.FortyEight.Fourier.Main
open RectangularH3.StationaryFourier129
noncomputable section

def phase131 (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))

theorem phase_sub131 (s t : ℝ) : phase131 s / phase131 t = phase131 (s-t) := by
  unfold phase131
  rw [←Complex.exp_sub]
  push_cast
  congr 1
  ring

theorem phase_small_inj131 {x y : ℝ} (hlo : -1 < x-y) (hhi : x-y < 1)
    (h : phase131 x = phase131 y) : x = y := by
  have he : phase131 (x-y)=1 := by
    rw [←phase_sub131,h]
    exact div_self (Complex.exp_ne_zero _)
  unfold phase131 at he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hn' : ((x-y : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hn
  have hh : x-y = (n : ℝ) := by
    simpa using congrArg Complex.re hn'
  have hnlo : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
  have hnhi : n < (1 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < (1 : ℝ) by linarith)
  have hn0 : n=0 := by omega
  have : x-y=0 := by simpa [hn0] using hh
  exact sub_eq_zero.mp this

def FourierRoot131 (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem root_isPrimitive131 (n : ℕ) [NeZero n] : IsPrimitiveRoot (FourierRoot131 n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

theorem root_norm131 (n : ℕ) [NeZero n] : ‖FourierRoot131 n‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (root_isPrimitive131 n).pow_eq_one (NeZero.ne n)

theorem root_pow_phase131 (n : ℕ) [NeZero n] (i : ℕ) :
    FourierRoot131 n ^ i = phase131 ((i : ℝ)/n) := by
  unfold FourierRoot131 phase131
  rw [←Complex.exp_nat_mul]
  push_cast
  ring_nf

def shortLambda131 (e b : ℕ) (j : Fin b) : ℂ :=
  if j.val < e then FourierRoot131 e ^ j.val else 2

theorem short_lambda_ne_zero131 {e b : ℕ} (j : Fin b) :
    shortLambda131 e b j ≠ 0 := by
  unfold shortLambda131
  split_ifs
  · exact pow_ne_zero _ (Complex.exp_ne_zero _)
  · norm_num

theorem short_ratio_injective131 {e b : ℕ} [NeZero e] [NeZero b]
    (heb : e<b) :
    Function.Injective (fun j : Fin b => FourierRoot131 b ^ j.val / shortLambda131 e b j) := by
  intro i j h
  by_cases hi : i.val<e <;> by_cases hj : j.val<e
  · simp only [shortLambda131,if_pos hi,if_pos hj] at h
    simp_rw [root_pow_phase131] at h
    rw [phase_sub131, phase_sub131] at h
    have he : (0:ℝ) < (e:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
    have hb : (0:ℝ) < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
    have hl : (e:ℝ)<b := by exact_mod_cast heb
    have hsign : (1 : ℝ)/b - 1/e < 0 :=
      sub_neg.mpr ((div_lt_div_iff₀ hb he).2 (by simpa using hl))
    have hwin (v : ℕ) (hv : v<e) : -1 < (v:ℝ)/b-(v:ℝ)/e ∧ (v:ℝ)/b-(v:ℝ)/e ≤ 0 := by
      have hv' : (v:ℝ)<e := by exact_mod_cast hv
      have hlt : (v:ℝ)/e < 1 := (div_lt_one he).2 hv'
      have hbv : 0 ≤ (v:ℝ)/b := by positivity
      constructor
      · linarith
      · have hid : (v:ℝ)/b-(v:ℝ)/e = (v:ℝ)*((1:ℝ)/b-1/e) := by ring
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt hsign)
    have hwi := hwin i.val hi
    have hwj := hwin j.val hj
    have hph := phase_small_inj131 (by linarith) (by linarith) h
    have hfac : (i.val:ℝ)*((1:ℝ)/b-1/e) = (j.val:ℝ)*((1:ℝ)/b-1/e) := by
      calc
        _ = (i.val:ℝ)/b-(i.val:ℝ)/e := by ring
        _ = (j.val:ℝ)/b-(j.val:ℝ)/e := hph
        _ = _ := by ring
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ (ne_of_lt hsign) hfac)
  · have hh := congrArg (fun z : ℂ => ‖z‖) h
    simp [shortLambda131,hi,hj,norm_pow,root_norm131] at hh
  · have hh := congrArg (fun z : ℂ => ‖z‖) h
    simp [shortLambda131,hi,hj,norm_pow,root_norm131] at hh
  · simp only [shortLambda131,if_neg hi,if_neg hj] at h
    have hh : FourierRoot131 b ^ i.val = FourierRoot131 b ^ j.val :=
      (div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp h
    exact Fin.ext ((root_isPrimitive131 b).pow_inj i.isLt j.isLt hh)

def shortEta131 (e b : ℕ) (j : Fin b) : ℂ :=
    (quarter130 * FourierRoot131 b ^ j.val) /
      (quarter130 * FourierRoot131 b ^ j.val - shortLambda131 e b j)

theorem short_quarter_norm131 {b : ℕ} [NeZero b] (j : Fin b) :
    ‖quarter130 * FourierRoot131 b ^ j.val‖ = (1/4 : ℝ) := by
  simp [norm_pow,quarter_norm130,root_norm131]

theorem short_gap131 {e b : ℕ} [NeZero e] [NeZero b] (j : Fin b) :
    quarter130 * FourierRoot131 b ^ j.val - shortLambda131 e b j ≠ 0 := by
  intro he
  have h := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp he)
  rw [short_quarter_norm131] at h
  by_cases hj : j.val<e <;> norm_num [shortLambda131,hj,norm_pow,root_norm131] at h

theorem short_eta_guards131 {e b : ℕ} [NeZero e] [NeZero b] (j : Fin b) :
    shortEta131 e b j ≠ 0 ∧ shortEta131 e b j ≠ 1 ∧
      ‖quarter130 * shortEta131 e b j / (shortEta131 e b j - 1)‖ ≤ (1/2 : ℝ) := by
  let u := quarter130*FourierRoot131 b^j.val
  let lam := shortLambda131 e b j
  have hu : u≠0 := mul_ne_zero quarter_ne_zero130 (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hl : lam≠0 := short_lambda_ne_zero131 j
  have hd : u-lam≠0 := short_gap131 j
  have hd1 : u/(u-lam)-1 = lam/(u-lam) := by field_simp; ring
  have hq : u/(u-lam) ≠ 1 := by
    intro h
    have hh : u/(u-lam)-1 = 0 := by rw [h,sub_self]
    rw [hd1] at hh
    exact div_ne_zero hl hd hh
  change u/(u-lam) ≠ 0 ∧ u/(u-lam) ≠ 1 ∧
    ‖quarter130*(u/(u-lam))/(u/(u-lam)-1)‖ ≤ (1/2:ℝ)
  refine ⟨div_ne_zero hu hd,hq,?_⟩
  rw [hd1]
  have hval : quarter130*(u/(u-lam))/(lam/(u-lam)) = quarter130*u/lam := by field_simp
  rw [hval,norm_div,norm_mul,quarter_norm130]
  change ((1/4:ℝ) * ‖quarter130 * FourierRoot131 b^j.val‖) / ‖lam‖ ≤ _
  rw [short_quarter_norm131]
  by_cases hj : j.val<e <;> norm_num [lam,shortLambda131,hj,norm_pow,root_norm131]

theorem short_eta_injective131 {e b : ℕ} [NeZero e] [NeZero b] (heb : e<b) :
    Function.Injective (shortEta131 e b) := by
  intro i j h
  have hi : quarter130*FourierRoot131 b^i.val-shortLambda131 e b i≠0 := short_gap131 i
  have hj : quarter130*FourierRoot131 b^j.val-shortLambda131 e b j≠0 := short_gap131 j
  unfold shortEta131 at h
  have h' := (div_eq_div_iff hi hj).mp h
  have hcross : FourierRoot131 b ^ i.val * shortLambda131 e b j =
      FourierRoot131 b ^ j.val * shortLambda131 e b i := by
    apply mul_left_cancel₀ quarter_ne_zero130
    linear_combination -h'
  apply short_ratio_injective131 heb
  exact (div_eq_div_iff (short_lambda_ne_zero131 i) (short_lambda_ne_zero131 j)).mpr hcross

#print axioms short_ratio_injective131
#print axioms short_gap131
#print axioms short_eta_guards131
#print axioms short_eta_injective131
end
end RectangularH3.FortyEight.FourierShort
