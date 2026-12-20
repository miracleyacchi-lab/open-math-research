import SharedSpineExactArithmetic
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.SharedSpine

/-- The precise two-regime reduction from paper (4) to (6), both with
the positive denominator cleared and at the lower alpha bound.
Here M = n*t and k = max M (L-C+M) is allowed to be supplied as two bounds. -/
theorem charge_reduce_to_knee (alpha f L C M k : ℚ)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hf : 0 < f) (hL : 0 < L) (hC : 0 < C)
    (hMC : M ≤ C)
    (hkM : M ≤ k) (hkC : L-C+M ≤ k) (hu1 : f/L ≤ 1)
    (hx : alpha * (k * (f/L)) < (1+f/L)*(1+alpha*(f/L))) :
    alpha * (M * (f/C)) < (1+f/C)*(1+alpha*(f/C)) := by
  let u := f/L
  let v := f/C
  have hu : 0 < u := div_pos hf hL
  have hv : 0 < v := div_pos hf hC
  have huL : u * L = f := (div_mul_cancel₀ f hL.ne')
  have hvC : v * C = f := (div_mul_cancel₀ f hC.ne')
  change alpha * (k*u) < (1+u)*(1+alpha*u) at hx
  change alpha * (M*v) < (1+v)*(1+alpha*v)
  rcases le_total L C with hLC | hCL
  · have hvu : v ≤ u := div_le_div_of_nonneg_left hf.le hL hLC
    have hcross := charge_ratio_cross_mono alpha v u hv.le hvu ha0 ha1 hu1
    have hsm : alpha * (M*u) ≤ alpha * (k*u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkM hu.le) ha0
    have hs := mul_lt_mul_of_pos_left (lt_of_le_of_lt hsm hx) hv
    have hfinal : u * (alpha*(M*v)) < u * ((1+v)*(1+alpha*v)) := by
      calc
        _ = v * (alpha*(M*u)) := by ring
        _ < v * ((1+u)*(1+alpha*u)) := hs
        _ ≤ _ := hcross
    exact lt_of_mul_lt_mul_left hfinal hu.le
  · have huv : u ≤ v := div_le_div_of_nonneg_left hf.le hC hCL
    have hdiff : 0 ≤ (C-M)*(v-u) :=
      mul_nonneg (sub_nonneg.mpr hMC) (sub_nonneg.mpr huv)
    have hline : (L-C+M)*u - M*v = (C-M)*(v-u) := by
      calc
        _ = u*L - v*C + (C-M)*(v-u) := by ring
        _ = _ := by rw [huL, hvC]; ring
    have hl : M*v ≤ (L-C+M)*u := by linarith only [hline, hdiff]
    have hl' : M*v ≤ k*u := hl.trans (mul_le_mul_of_nonneg_right hkC hu.le)
    have hf1 : 1+u ≤ 1+v := add_le_add_right huv 1
    have hf2 : 1+alpha*u ≤ 1+alpha*v :=
      add_le_add_right (mul_le_mul_of_nonneg_left huv ha0) 1
    have h1 : 0 ≤ 1+v := by linarith
    have h2 : 0 ≤ 1+alpha*u := by linarith [mul_nonneg ha0 hu.le]
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl' ha0) hx).trans_le
      (mul_le_mul hf1 hf2 h2 h1)

/-- For the half-width strip, every high-size knee is at least as
restrictive as the single paper corner (n,f,t)=(10,10,1). -/
theorem half_width_knee_contradiction (n f t : ℚ) (hn : 10 ≤ n)
    (hf : 10 ≤ f) (ht : 1 ≤ t) :
    let C := max ((t+1)*(f+2*n)) ((t+2)*(f+n))
    ¬ (838/1000 : ℚ) * ((n*t)*(f/C)) < (1+f/C)*(1+(838/1000)*(f/C)) := by
  dsimp only
  let C := max ((t+1)*(f+2*n)) ((t+2)*(f+n))
  let C0 := max (2*(f+20)) (3*(f+10))
  let A : ℚ := 838/1000
  change ¬ A * ((n*t)*(f/C)) < (1+f/C)*(1+A*(f/C))
  have hn0 : 0 ≤ n := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hf0 : 0 < f := by linarith
  have hA : 0 ≤ A := by norm_num [A]
  have hA1 : A ≤ 1 := by norm_num [A]
  have hC0 : 0 < C0 := lt_of_lt_of_le (by linarith : 0 < 2*(f+20)) (le_max_left _ _)
  have hlow : C0 ≤ C := by
    apply max_le
    · exact (mul_le_mul (by linarith : 2 ≤ t+1) (by linarith : f+20 ≤ f+2*n)
        (by linarith) (by linarith)).trans (le_max_left _ _)
    · exact (mul_le_mul (by linarith : 3 ≤ t+2) (by linarith : f+10 ≤ f+n)
        (by linarith) (by linarith)).trans (le_max_right _ _)
  have hC : 0 < C := hC0.trans_le hlow
  have hhigh : 10*C ≤ (n*t)*C0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 10)]
    apply max_le
    · have h1 : 10*(f+2*n) ≤ n*(f+20) := by nlinarith [mul_nonneg hf0.le (sub_nonneg.mpr hn)]
      calc
        _ = (t+1)*(10*(f+2*n)) := by ring
        _ ≤ (2*t)*(n*(f+20)) :=
          mul_le_mul (by linarith) h1 (by nlinarith) (by linarith)
        _ = (n*t)*(2*(f+20)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hn0 ht0)
    · have h1 : 10*(f+n) ≤ n*(f+10) := by nlinarith [mul_nonneg hf0.le (sub_nonneg.mpr hn)]
      calc
        _ = (t+2)*(10*(f+n)) := by ring
        _ ≤ (3*t)*(n*(f+10)) :=
          mul_le_mul (by linarith) h1 (by nlinarith) (by linarith)
        _ = (n*t)*(3*(f+10)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hn0 ht0)
  let u := f/C
  let v := f/C0
  have hu : 0 < u := div_pos hf0 hC
  have huv : u ≤ v := div_le_div_of_nonneg_left hf0.le hC0 hlow
  have hv1 : v ≤ 1 := (div_le_iff₀ hC0).2
    (by simpa using (show f ≤ C0 from (show f ≤ 2*(f+20) by linarith).trans (le_max_left _ _)))
  have hv0 : (10/60 : ℚ) ≤ v := (le_div_iff₀ hC0).2 (by
    have h : C0 ≤ 6*f := max_le (by linarith) (by linarith)
    linarith)
  have hscale : 10*v ≤ (n*t)*u := by
    dsimp only [u,v]
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_div_iff₀ hC0 hC).2
    nlinarith [mul_le_mul_of_nonneg_right hhigh hf0.le]
  intro H
  change A*((n*t)*u) < (1+u)*(1+A*u) at H
  have H' : A*(10*v) < (1+v)*(1+A*v) := by
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hscale hA) H).trans_le
      (mul_le_mul (add_le_add_right huv 1)
        (add_le_add_right (mul_le_mul_of_nonneg_left huv hA) 1)
        (by linarith [mul_nonneg hA hu.le]) (by linarith [huv, hu.le]))
  have hcross := charge_ratio_cross_mono A (10/60) v (by norm_num) hv0 hA hA1 hv1
  have hs := mul_lt_mul_of_pos_left H' (show (0:ℚ) < 10/60 by norm_num)
  have hfin : v * (A*(10*(10/60))) < v * ((1+10/60)*(1+A*(10/60))) := by
    calc
      _ = (10/60) * (A*(10*v)) := by ring
      _ < (10/60) * ((1+v)*(1+A*v)) := hs
      _ ≤ _ := hcross
  exact exact_corner_contradictions.2.2.2
    (lt_of_mul_lt_mul_left hfin (le_trans hu.le huv))

/-- Direct arithmetic exclusion of the original (4), already at the
high-a thresholds of SHARED_SPINE §2, without the three finite cases.
No geometric hypothesis is supplied here: (4) must be produced physically. -/
theorem half_width_no_charge (alpha n f t L : ℚ)
    (ha : 838/1000 ≤ alpha) (hn : 10 ≤ n) (hf : 10 ≤ f) (ht : 1 ≤ t)
    (hL : 0 < L) (hu : f/L ≤ 1) :
    let C := max ((t+1)*(f+2*n)) ((t+2)*(f+n))
    let k := max (n*t) (L-C+n*t)
    ¬ k * (f/L) < (1+f/L)*(1/alpha+f/L) := by
  dsimp only
  let C := max ((t+1)*(f+2*n)) ((t+2)*(f+n))
  let M := n*t
  let k := max M (L-C+M)
  let A : ℚ := 838/1000
  change ¬ k*(f/L) < (1+f/L)*(1/alpha+f/L)
  intro hc
  have hA : 0 < A := by norm_num [A]
  have hA1 : A ≤ 1 := by norm_num [A]
  have hfa : 0 < f := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hMC : M ≤ C := by
    have H : t*n ≤ (t+1)*(f+2*n) :=
      mul_le_mul (by linarith : t ≤ t+1) (by linarith : n ≤ f+2*n)
        (by linarith) (by linarith)
    exact (by simpa [M, mul_comm] using H : M ≤ (t+1)*(f+2*n)).trans
      (le_max_left _ _)
  have hC : 0 < C := (mul_pos (by linarith : 0 < t+1)
    (by linarith : 0 < f+2*n)).trans_le (le_max_left _ _)
  have hweak : k*(f/L) < (1+f/L)*(1/A+f/L) := hc.trans_le
    (mul_le_mul_of_nonneg_left
      (add_le_add_left (one_div_le_one_div_of_le hA ha) (f/L))
      (by linarith [div_pos hfa hL]))
  have hscaled := mul_lt_mul_of_pos_left hweak hA
  have hdenom : A*((1+f/L)*(1/A+f/L)) = (1+f/L)*(1+A*(f/L)) := by
    field_simp
  rw [hdenom] at hscaled
  exact half_width_knee_contradiction n f t hn hf ht
    (charge_reduce_to_knee A f L C M k hA.le hA1 hfa hL hC hMC
      (le_max_left _ _) (le_max_right _ _) hu hscaled)

#print axioms charge_reduce_to_knee
#print axioms half_width_knee_contradiction
#print axioms half_width_no_charge
end RectangularH3.SharedSpine
