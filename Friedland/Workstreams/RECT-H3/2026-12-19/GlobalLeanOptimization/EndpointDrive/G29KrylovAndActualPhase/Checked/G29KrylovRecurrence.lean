import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace RectangularH3.Krylov
open Matrix Polynomial Finset
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def trunc (s : ℕ → K) (m : ℕ) : K[X] :=
  ∑ i ∈ range m, monomial i (s i)

theorem trunc_coeff (s : ℕ → K) (m i : ℕ) :
    (trunc s m).coeff i = if i < m then s i else 0 := by
  classical
  simp [trunc, coeff_monomial, eq_comm]

theorem trunc_natDegree_lt (s : ℕ → K) {m : ℕ} (h : 0 < m) :
    (trunc s m).natDegree < m := by
  have hm : (trunc s m).natDegree ≤ m-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [trunc_coeff, if_neg (by omega)]
  omega

def moments (N : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (i : ℕ) : K :=
  u ⬝ᵥ ((N ^ i).mulVec v)

theorem reverse_coeff (N : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n) :
    N.charpoly.reverse.coeff k = N.charpoly.coeff (n-k) := by
  rw [coeff_reverse, N.charpoly_natDegree_eq_dim, Fintype.card_fin, revAt_le hk]

theorem reverse_natDegree_le_dim (N : Matrix (Fin n) (Fin n) K) :
    N.charpoly.reverse.natDegree ≤ n := by
  simpa only [N.charpoly_natDegree_eq_dim, Fintype.card_fin] using
    N.charpoly.reverse_natDegree_le

theorem reverse_coeff_zero (N : Matrix (Fin n) (Fin n) K) :
    N.charpoly.reverse.coeff 0 = 1 := by
  rw [reverse_coeff N 0 (Nat.zero_le _), Nat.sub_zero]
  have h := N.charpoly_monic.leadingCoeff
  rwa [leadingCoeff, N.charpoly_natDegree_eq_dim, Fintype.card_fin] at h

theorem det_ne_zero_of_reverse_degree (N : Matrix (Fin n) (Fin n) K)
    (hd : N.charpoly.reverse.natDegree = n) : N.det ≠ 0 := by
  have hz : N.charpoly.reverse ≠ 0 := by
    intro e
    simpa [e] using (reverse_coeff_zero N)
  have h := leadingCoeff_ne_zero.mpr hz
  rw [leadingCoeff, hd, reverse_coeff N n le_rfl, Nat.sub_self] at h
  rw [N.det_eq_sign_charpoly_coeff]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

private theorem recurrence_at (N : Matrix (Fin n) (Fin n) K)
    (u v : Fin n → K) (t : ℕ) (ht : n ≤ t) :
    ∑ k ∈ range (n+1), N.charpoly.reverse.coeff k * moments N u v (t-k) = 0 := by
  have hch := N.aeval_self_charpoly
  rw [aeval_eq_sum_range, N.charpoly_natDegree_eq_dim, Fintype.card_fin] at hch
  have href : ∑ k ∈ range (n+1), N.charpoly.reverse.coeff k • N^(n-k) = 0 := by
    rw [← Finset.sum_range_reflect (fun j => N.charpoly.coeff j • N ^ j)] at hch
    simp only [Nat.add_sub_cancel] at hch
    convert hch using 1
    apply sum_congr rfl
    intro k hk
    rw [reverse_coeff N k (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))]
  have hshift := congrArg (fun W : Matrix (Fin n) (Fin n) K => W * N ^ (t-n)) href
  simp only [Finset.sum_mul, Matrix.smul_mul, zero_mul] at hshift
  have h0 : ∑ k ∈ range (n+1), N.charpoly.reverse.coeff k • N^(t-k) = 0 := by
    convert hshift using 1
    apply sum_congr rfl
    intro k hk
    rw [← pow_add]
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have he : n-k+(t-n)=t-k := by omega
    rw [he]
  have hz := congrArg (fun A : Matrix (Fin n) (Fin n) K => u ⬝ᵥ (A.mulVec v)) h0
  simpa only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.zero_mulVec, dotProduct_zero, moments] using hz

theorem charpoly_recurrence (N : Matrix (Fin n) (Fin n) K) (u v : Fin n → K)
    (hn : 0<n) :
    ∃ T : K[X], T.natDegree<n ∧
      X^(2*n) ∣ (N.charpoly.reverse * trunc (moments N u v) (2*n) - T) := by
  let S := trunc (moments N u v) (2*n)
  let R := N.charpoly.reverse
  let T := trunc (fun t => (R*S).coeff t) n
  refine ⟨T, trunc_natDegree_lt _ hn, ?_⟩
  rw [Polynomial.X_pow_dvd_iff]
  intro t ht
  change (R*S-T).coeff t = 0
  rw [coeff_sub]
  by_cases htn : t<n
  · simp [T, trunc_coeff, htn]
  · have ht' : n≤t := Nat.le_of_not_gt htn
    have hT : T.coeff t = 0 := by simp [T, trunc_coeff, htn]
    rw [hT, sub_zero, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => R.coeff i * S.coeff j)]
    have hsub : range (n+1) ⊆ range (t+1) := range_mono (Nat.succ_le_succ ht')
    rw [← sum_subset hsub (fun k _ hk => by
      have hkn : n<k := by simpa using hk
      rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le_dim N).trans_lt hkn), zero_mul])]
    have hm : ∑ k ∈ range (n+1), R.coeff k * S.coeff (t-k) =
        ∑ k ∈ range (n+1), R.coeff k * moments N u v (t-k) := by
      apply sum_congr rfl
      intro k _
      simp [S, trunc_coeff, show t-k < 2*n by omega]
    rw [hm]
    exact recurrence_at N u v t ht'

#print axioms charpoly_recurrence
#print axioms det_ne_zero_of_reverse_degree
end
end RectangularH3.Krylov
