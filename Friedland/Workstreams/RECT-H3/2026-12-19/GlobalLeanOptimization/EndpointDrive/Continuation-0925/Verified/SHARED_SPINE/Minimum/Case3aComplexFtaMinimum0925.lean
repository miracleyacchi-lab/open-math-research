/- Calculus-free algebraic closure of ℂ: minimum modulus and the first
   nonconstant Taylor coefficient.  The direction uses the stock complex power. -/
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial

namespace RectangularH3.Backwards107
open Polynomial

private theorem complex_polynomial_root_of_minimum_0925 (p : Polynomial ℂ)
    (hp : 0 < p.degree) : ∃ z : ℂ, p.IsRoot z := by
  obtain ⟨z₀, hmin⟩ := p.exists_forall_norm_le
  by_contra! hroot
  let q := p.comp (X + C z₀)
  let a := q.eval 0
  have ha : a ≠ 0 := by simpa [a, q, IsRoot, eval_comp] using hroot z₀
  have hminq (z : ℂ) : ‖a‖ ≤ ‖q.eval z‖ := by
    simpa [a, q, eval_comp] using hmin (z + z₀)
  let s := q - C a
  have hs : s ≠ 0 := by
    intro h
    have hqa : q = C a := sub_eq_zero.mp h
    have hdeg : q.natDegree = p.natDegree := by
      simp [q, natDegree_comp]
    have hzero : q.natDegree = 0 := by rw [hqa, natDegree_C]
    exact (ne_of_gt (natDegree_pos_iff_degree_pos.mpr hp)) (hdeg.symm.trans hzero)
  have hs₀ : s.coeff 0 = 0 := by simp [s, a, coeff_zero_eq_eval_zero]
  let n := s.natTrailingDegree
  have hn : n ≠ 0 := natTrailingDegree_ne_zero.mpr ⟨hs, hs₀⟩
  have hdvd : X ^ n ∣ s :=
    X_pow_dvd_iff.mpr fun _ hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨r, hr⟩ := hdvd
  have hcoeff : s.coeff n = r.eval 0 := by simp [hr, coeff_X_pow_mul', coeff_zero_eq_eval_zero]
  have hr₀ : r.eval 0 ≠ 0 := hcoeff ▸ coeff_natTrailingDegree_ne_zero.mpr hs
  let k := -a / r.eval 0
  let w : ℂ := k ^ ((n : ℂ)⁻¹)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hw : w ^ n = k := by
    change (k ^ ((n : ℂ)⁻¹)) ^ n = k
    rw [← Complex.cpow_nat_mul, mul_inv_cancel₀ hnC, Complex.cpow_one]
  let err (t : ℝ) := 1 - r.eval ((t : ℂ) * w) / r.eval 0
  have hcont : Continuous err := by
    unfold err
    exact continuous_const.sub ((r.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const)).div_const (r.eval 0))
  have herr₀ : err 0 = 0 := by simp [err, hr₀]
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) (1/2) (by norm_num)
  let t : ℝ := min (δ/2) (1/2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hdist : dist t (0 : ℝ) < δ := by
    simpa [Real.dist_eq, abs_of_pos ht] using htδ
  have herr : ‖err t‖ < 1/2 := by simpa [dist_eq_norm, herr₀] using hclose hdist
  let u : ℝ := t ^ n
  have hu : 0 < u := pow_pos ht _
  have hu1 : u ≤ 1 := pow_le_one₀ ht.le ht1
  let z := (t : ℂ) * w
  have hzpow : z ^ n = (u : ℂ) * k := by simp [z, u, mul_pow, hw]
  have hzsub : q.eval z - a = z ^ n * r.eval z := by
    simpa [s] using congrArg (Polynomial.eval z) hr
  have hzeval : q.eval z = a * ((1 - (u : ℂ)) + (u : ℂ) * err t) := by
    calc
      q.eval z = a + (q.eval z - a) := by ring
      _ = _ := by rw [hzsub, hzpow]; dsimp [k, err, z]; ring
  have hnorm : ‖(1 - (u : ℂ)) + (u : ℂ) * err t‖ < 1 := calc
    _ ≤ ‖1 - (u : ℂ)‖ + ‖(u : ℂ) * err t‖ := norm_add_le _ _
    _ = (1 - u) + u * ‖err t‖ := by
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu1),
        Real.norm_of_nonneg hu.le]
    _ < 1 := by linarith [mul_lt_mul_of_pos_left herr hu]
  have hm := hminq z
  rw [hzeval, norm_mul] at hm
  exact not_le_of_gt (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hnorm) hm

theorem case3a_complex_alg_closed_minimum_0925 : IsAlgClosed ℂ :=
  IsAlgClosed.of_exists_root _ fun p _ hp =>
    complex_polynomial_root_of_minimum_0925 p (degree_pos_of_irreducible hp)

#print axioms case3a_complex_alg_closed_minimum_0925
end RectangularH3.Backwards107
