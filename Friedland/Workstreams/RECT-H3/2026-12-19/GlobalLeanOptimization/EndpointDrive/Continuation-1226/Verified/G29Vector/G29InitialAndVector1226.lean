import G29KrylovBezout

namespace RectangularH3.Krylov

open Matrix Polynomial Finset
open scoped BigOperators Matrix
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- An exact vector relation travels to every translated observed moment.
No scalar recurrence fitted from numerical observations is used. -/
theorem observed_recurrence_of_vector1226
    (A : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (Q : K[X])
    (hv : (∑ k ∈ range (n+1), Q.coeff k • A^(n-k)).mulVec v = 0)
    (t : ℕ) (ht : n ≤ t) :
    ∑ k ∈ range (n+1), Q.coeff k * moments A u v (t-k) = 0 := by
  have hz :
      (((A^(t-n)) * (∑ k ∈ range (n+1), Q.coeff k • A^(n-k))).mulVec v) = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  simp only [Finset.mul_sum, Matrix.mul_smul] at hz
  have hpow : ∑ k ∈ range (n+1), Q.coeff k • (A^(t-n) * A^(n-k)) =
      ∑ k ∈ range (n+1), Q.coeff k • A^(t-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← pow_add, show t-n+(n-k)=t-k by omega]
  rw [hpow] at hz
  have h := congrArg (fun w : Fin n → K => u ⬝ᵥ w) hz
  simpa only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_zero, moments] using h

/-- The accepted Bézout determinant consumer also works with only the first
n scalar moments, provided the *same matrix* has the exact vector relation. -/
theorem det_ne_zero_of_initial_moments_and_vector1226
    (A : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (s : ℕ → K)
    (P Q U V : K[X])
    (hm : ∀ i<n, s i=moments A u v i)
    (hv : (∑ k ∈ range (n+1), Q.coeff k • A^(n-k)).mulVec v = 0)
    (hdegQ : Q.natDegree=n) (hdegP : P.natDegree<n)
    (hpade : X^n ∣ (Q * trunc s n - P)) (hbez : U*Q+V*P=1) :
    A.det ≠ 0 := by
  apply det_ne_zero_of_krylov_bezout A u v P Q U V hdegQ hdegP _ hbez
  rw [Polynomial.X_pow_dvd_iff]
  intro t ht
  rw [coeff_sub, sub_eq_zero]
  by_cases htn : t < n
  · have he := (Polynomial.X_pow_dvd_iff.mp hpade) t htn
    rw [coeff_sub, sub_eq_zero] at he
    rw [← he]
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp' : p.2 < n := by omega
    have hp'' : p.2 < 2*n := by omega
    simp only [trunc_coeff, if_pos hp', if_pos hp'', hm _ hp']
  · have ht' : n ≤ t := Nat.le_of_not_gt htn
    rw [coeff_eq_zero_of_natDegree_lt (hdegP.trans_le ht'), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => Q.coeff i * (trunc (moments A u v) (2*n)).coeff j)]
    have hsub : range (n+1) ⊆ range (t+1) := range_mono (Nat.succ_le_succ ht')
    rw [← sum_subset hsub (fun k _ hk => by
      have hkn : n < k := by simpa using hk
      rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < k by omega), zero_mul])]
    have hchange : (∑ k ∈ range (n+1),
        Q.coeff k * (trunc (moments A u v) (2*n)).coeff (t-k)) =
        ∑ k ∈ range (n+1), Q.coeff k * moments A u v (t-k) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [trunc_coeff, show t-k < 2*n by omega]
    rw [hchange]
    exact observed_recurrence_of_vector1226 A u v Q hv t ht'

#print axioms observed_recurrence_of_vector1226
#print axioms det_ne_zero_of_initial_moments_and_vector1226
end
end RectangularH3.Krylov
