import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace ResearchVerification.Friedland.SparseRootNorm

open Polynomial

variable {K : Type*} [Field K]

/-- The polynomial norm obtained by eliminating a square root of `X * (1 - X)`. -/
noncomputable def norm (A B : K[X]) : K[X] := B ^ 2 - X * (1 - X) * A ^ 2

/-- The valuation at zero of `X * (1 - X)` is odd, so it cannot be a square
in the rational function field. Consequently the norm of a nonzero pair is nonzero. -/
theorem norm_ne_zero (A B : K[X]) (hAB : A ≠ 0 ∨ B ≠ 0) : norm A B ≠ 0 := by
  have h1 : (1 - X : K[X]) ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0 : K)) h
    simp at he
  by_cases ha : A = 0
  · have hb : B ≠ 0 := by simpa [ha] using hAB
    simpa [norm, ha] using pow_ne_zero 2 hb
  by_cases hb : B = 0
  · have hp : (X : K[X]) * (1 - X) * A ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero X_ne_zero h1) (pow_ne_zero 2 ha)
    simpa [norm, hb] using neg_ne_zero.mpr hp
  intro hz
  have heq : B ^ 2 = X * (1 - X) * A ^ 2 := sub_eq_zero.mp hz
  have hm := congrArg (Polynomial.rootMultiplicity (0 : K)) heq
  have hx : Polynomial.rootMultiplicity (0 : K) (X : K[X]) = 1 := by
    simpa using (Polynomial.rootMultiplicity_X_sub_C_self (R := K) (x := 0))
  have h1m : Polynomial.rootMultiplicity (0 : K) (1 - X : K[X]) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp [Polynomial.IsRoot]
  rw [pow_two, pow_two,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hb),
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero (mul_ne_zero X_ne_zero h1) (mul_ne_zero ha ha)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero h1),
    Polynomial.rootMultiplicity_mul (mul_ne_zero ha ha), hx, h1m] at hm
  omega

/-- On the root locus of `t^a + t - 1`, the exponent relation turns `t^L`
into a square root of `t * (1 - t)`. A vanishing sparse expression therefore
also vanishes under the polynomial norm. -/
theorem eval_norm_eq_zero (A B : K[X]) (t : K) {a L : ℕ}
    (hL : 2 * L = a + 1) (hroot : t ^ a + t - 1 = 0)
    (hvanish : t ^ L * A.eval t + B.eval t = 0) :
    (norm A B).eval t = 0 := by
  have hta : t ^ a = 1 - t := by linear_combination hroot
  have hpower : (t ^ L) ^ 2 = t * (1 - t) := by
    calc
      (t ^ L) ^ 2 = t ^ (2 * L) := by rw [← pow_mul, Nat.mul_comm L 2]
      _ = t ^ (a + 1) := by rw [hL]
      _ = t * (1 - t) := by rw [pow_succ, hta]; ring
  have hB : B.eval t = -(t ^ L * A.eval t) := by linear_combination hvanish
  simp only [norm, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [hB]
  calc
    (-(t ^ L * A.eval t)) ^ 2 - t * (1 - t) * A.eval t ^ 2 =
        ((t ^ L) ^ 2 - t * (1 - t)) * A.eval t ^ 2 := by ring
    _ = 0 := by rw [hpower]; ring

/-- Elimination doubles the coefficient degrees and adds at most two. -/
theorem norm_natDegree_le (A B : K[X]) :
    (norm A B).natDegree ≤ max (2 * B.natDegree) (2 * A.natDegree + 2) := by
  apply Polynomial.natDegree_sub_le_of_le
  · exact le_of_eq (Polynomial.natDegree_pow B 2)
  · have hX : (X : K[X]).natDegree ≤ 1 := by simp
    have h1X : (1 - X : K[X]).natDegree ≤ 1 := by
      simpa using (Polynomial.natDegree_sub_le (1 : K[X]) X)
    have hprod : ((X : K[X]) * (1 - X)).natDegree ≤ 2 := by
      simpa using Polynomial.natDegree_mul_le_of_le hX h1X
    have hpow : (A ^ 2).natDegree ≤ 2 * A.natDegree :=
      le_of_eq (Polynomial.natDegree_pow A 2)
    have := Polynomial.natDegree_mul_le_of_le hprod hpow
    simpa [Nat.add_comm] using this

/-- Any finite set of common zeros of the sparse expression and the defining
root polynomial has a uniform size bound independent of `a` and `L`. -/
theorem sparse_shared_roots_card_le (A B : K[X]) (hAB : A ≠ 0 ∨ B ≠ 0)
    {a L : ℕ} (hL : 2 * L = a + 1) (S : Finset K)
    (hroots : ∀ t ∈ S, t ^ a + t - 1 = 0)
    (hvanish : ∀ t ∈ S, t ^ L * A.eval t + B.eval t = 0) :
    S.card ≤ max (2 * B.natDegree) (2 * A.natDegree + 2) := by
  classical
  have hsubset : S.val ⊆ (norm A B).roots := by
    intro t ht
    apply (Polynomial.mem_roots (norm_ne_zero A B hAB)).mpr
    exact eval_norm_eq_zero A B t hL (hroots t ht) (hvanish t ht)
  exact (Polynomial.card_le_degree_of_subset_roots hsubset).trans (norm_natDegree_le A B)

theorem sparse_shared_roots_card_le_twice (A B : K[X]) (hAB : A ≠ 0 ∨ B ≠ 0)
    {a L d : ℕ} (hL : 2 * L = a + 1) (hA : A.natDegree < d) (hB : B.natDegree < d)
    (S : Finset K) (hroots : ∀ t ∈ S, t ^ a + t - 1 = 0)
    (hvanish : ∀ t ∈ S, t ^ L * A.eval t + B.eval t = 0) : S.card ≤ 2 * d := by
  have h := sparse_shared_roots_card_le A B hAB hL S hroots hvanish
  omega

#print axioms norm_ne_zero
#print axioms eval_norm_eq_zero
#print axioms norm_natDegree_le
#print axioms sparse_shared_roots_card_le
#print axioms sparse_shared_roots_card_le_twice

end ResearchVerification.Friedland.SparseRootNorm
