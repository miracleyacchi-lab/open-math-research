import G29KrylovPolynomialReceipt

namespace RectangularH3.Krylov
open Polynomial Matrix
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxHeartbeats 2400000

def tapePoly40 (w l : ℕ) : ℕ[X] := tracePoly (digit (2^40) w) l

theorem trace_coeff_ge (x : ℕ → ℕ) {l k : ℕ} (h : l≤k) :
    (tracePoly x l).coeff k = 0 := by
  classical
  have hk : ¬ k<l := Nat.not_lt_of_ge h
  simp [tracePoly, coeff_monomial, eq_comm, hk]

lemma poly_tape_coeff_bound (w l limit : ℕ) (hd : ∀ i<l, digit (2^40) w i≤limit) :
    ∀ i, (tapePoly40 w l).coeff i≤limit := by
  intro i
  by_cases hi : i<l
  · rw [tapePoly40, coeff_tracePoly _ hi]
    exact hd i hi
  · rw [tapePoly40, trace_coeff_ge _ (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

lemma trace_deg_le (x : ℕ → ℕ) {m : ℕ} (hm : 0<m) :
    (tracePoly x m).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact trace_coeff_ge _ (by omega)

lemma mod_trace_deg_le (x : ℕ → ℕ) {m : ℕ} (hm : 0<m) :
    (modPoly (tracePoly x m)).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Polynomial.coeff_map, trace_coeff_ge _ (by omega), map_zero]

def tapeMom40 (w i : ℕ) : ZMod 1009 := digit (2^40) w i

lemma mod_trace_moment (w m : ℕ) : modPoly (tapePoly40 w m) = trunc (tapeMom40 w) m := by
  ext i
  rw [Polynomial.coeff_map, trunc_coeff, tapePoly40]
  by_cases h : i<m
  · rw [coeff_tracePoly _ h, if_pos h]
    rfl
  · rw [trace_coeff_ge _ (Nat.le_of_not_gt h), map_zero, if_neg h]

/-- Read the supplied fixed Krylov witness without trusting its generator.
Both large products are kernel checks over packed integers; all no-carry
and degree assumptions are in the theorem. -/
theorem det_of_krylov_tapes40 {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 1009))
    (u v : Fin n → ZMod 1009) (p q U V S C₀ C₁ : ℕ)
    (hn : 0<n) (hb : n≤2208)
    (hFitP : p < (2^40)^n) (hFitQ : q < (2^40)^(n+1))
    (hFitU : U < (2^40)^n) (hFitV : V < (2^40)^n)
    (hFitS : S < (2^40)^(2*n))
    (hFit0 : C₀ < (2^40)^(2*n)) (hFit1 : C₁ < (2^40)^(2*n))
    (hP : ∀ i<n, digit (2^40) p i≤1008) (hQ : ∀ i<n+1, digit (2^40) q i≤1008)
    (hU : ∀ i<n, digit (2^40) U i≤1008) (hV : ∀ i<n, digit (2^40) V i≤1008)
    (hS : ∀ i<2*n, digit (2^40) S i≤1008)
    (hC₀ : ∀ i<2*n, digit (2^40) C₀ i≤2^24-1)
    (hC₁ : ∀ i<2*n, digit (2^40) C₁ i≤2^24-1)
    (hLead : (digit (2^40) q n : ZMod 1009) ≠ 0)
    (ep : (q*S) % (2^40)^(2*n) = (p+1009*C₀) % (2^40)^(2*n))
    (eb : U*q+V*p = 1+1009*C₁)
    (hm : ∀ k<2*n, tapeMom40 S k = moments N u v k) :
    N.det≠0 := by
  have hqdeg' := mod_trace_deg_le (digit (2^40) q) (show 0<n+1 by omega)
  have hqdeg : (modPoly (tapePoly40 q (n+1))).natDegree=n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (by simpa [tapePoly40] using hqdeg')
    rw [coeff_map, tapePoly40, coeff_tracePoly _ (Nat.lt_succ_self _)]
    exact hLead
  have hpdeg' := mod_trace_deg_le (digit (2^40) p) hn
  have hpdeg : (modPoly (tapePoly40 p n)).natDegree<n := by
    unfold tapePoly40
    omega
  have hbdeg :
      (tapePoly40 U n*tapePoly40 q (n+1)+tapePoly40 V n*tapePoly40 p n).natDegree<2*n := by
    have hu := trace_deg_le (digit (2^40) U) hn
    have hv := trace_deg_le (digit (2^40) V) hn
    have hp' := trace_deg_le (digit (2^40) p) hn
    have hq := trace_deg_le (digit (2^40) q) (show 0<n+1 by omega)
    unfold tapePoly40
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  apply det_of_temporal_polynomial_receipts N u v (tapeMom40 S)
    (tapePoly40 U n) (tapePoly40 q (n+1)) (tapePoly40 V n)
    (tapePoly40 p n) (tapePoly40 S (2*n)) (tapePoly40 C₀ (2*n)) (tapePoly40 C₁ (2*n))
    hb hm (mod_trace_moment S (2*n)) hqdeg hpdeg hbdeg
    (poly_tape_coeff_bound _ _ _ hU) (poly_tape_coeff_bound _ _ _ hQ)
    (poly_tape_coeff_bound _ _ _ hV) (poly_tape_coeff_bound _ _ _ hP)
    (poly_tape_coeff_bound _ _ _ hS)
    (poly_tape_coeff_bound _ _ _ hC₀) (poly_tape_coeff_bound _ _ _ hC₁)
  · unfold tapePoly40
    rw [eval_digit_trace (by decide) hFitQ,eval_digit_trace (by decide) hFitS,
        eval_digit_trace (by decide) hFitP,eval_digit_trace (by decide) hFit0]
    exact ep
  · unfold tapePoly40
    rw [eval_digit_trace (by decide) hFitU,eval_digit_trace (by decide) hFitQ,
        eval_digit_trace (by decide) hFitV,eval_digit_trace (by decide) hFitP,
        eval_digit_trace (by decide) hFit1]
    exact eb

#print axioms det_of_krylov_tapes40
end
end RectangularH3.Krylov
