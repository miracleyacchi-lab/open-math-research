import G29KrylovPackedPolynomial
import G29KrylovStream

namespace RectangularH3.Krylov
open Polynomial Matrix
open scoped BigOperators Matrix

/-- Fix the physical row and pack only the time index. The finite sums are
abstract: the arithmetic checker may sum just the nonzero row entries. -/
theorem temporal_step_of_exact_pack {n m : ℕ}
    (hn : n ≤ 2208) (A : Matrix (Fin n) (Fin n) ℕ)
    (S T U : Fin n → ℕ[X])
    (ha : ∀ i j, A i j ≤ 1008)
    (hs : ∀ j k, k < m → (S j).coeff k ≤ 1023)
    (ht : ∀ i k, k < m → (T i).coeff k ≤ 1023)
    (hu : ∀ i k, k < m → (U i).coeff k ≤ 2^22-1)
    (he : ∀ i, (∑ j, A i j * (S j).eval (2^32)) % (2^32)^m =
      ((T i).eval (2^32) + 1009 * (U i).eval (2^32)) % (2^32)^m) :
    ∀ i k, k < m →
      (∑ j, (A i j : ZMod 1009) * ((S j).coeff k : ZMod 1009)) =
        ((T i).coeff k : ZMod 1009) := by
  intro i k hk
  let W : ℕ[X] := ∑ j, C (A i j) * S j
  have hw (k : ℕ) : W.coeff k = ∑ j, A i j * (S j).coeff k := by simp [W]
  have hA (k : ℕ) (hk : k<m) : W.coeff k < 2^32 := by
    rw [hw]
    calc
      (∑ j, A i j * (S j).coeff k) ≤ ∑ _ : Fin n, 1008*1023 :=
        Finset.sum_le_sum (fun j _ => Nat.mul_le_mul (ha i j) (hs j k hk))
      _ = n*(1008*1023) := by simp
      _ ≤ 2208*(1008*1023) := Nat.mul_le_mul_right _ hn
      _ < 2^32 := by decide
  have hB (k : ℕ) (hk : k<m) : (T i).coeff k + 1009 * (U i).coeff k < 2^32 := by
    calc
      _ ≤ 1023 + 1009*(2^22-1) := Nat.add_le_add (ht i k hk) (Nat.mul_le_mul_left _ (hu i k hk))
      _ < 2^32 := by decide
  have hW : W.eval (2^32) = ∑ j, A i j * (S j).eval (2^32) := by simp [W, eval_finsetSum]
  have hh := prefix_coeff_mod_of_packed_eval (m:=m) (p:=1009)
    (by decide : 0<(2:ℕ)^32) W (T i) (U i) hA hB (hW.symm ▸ he i) k hk
  simp only [coeff_map, hw, map_sum, map_mul] at hh
  exact hh

/-- The verified packed recurrence, a shared intermediate state, and a
verified observer give the same moments as one continuous exact chain. -/
theorem temporal_moments_from_steps {K : Type*} [Field K] {n start m : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (u v : Fin n → K)
    (state : ℕ → Fin n → K) (s : ℕ → K)
    (hinit : state 0 = (N^start).mulVec v)
    (hstep : ∀ k<m, state (k+1) = N.mulVec (state k))
    (hobs : ∀ k<m, s (start+k) = u ⬝ᵥ state k) :
    state m = (N^(start+m)).mulVec v ∧
      ∀ k<m, s (start+k) = moments N u v (start+k) := by
  have h (k : ℕ) (hk : k≤m) : state k=(N^(start+k)).mulVec v := by
    induction k with
    | zero => simpa using hinit
    | succ k ih =>
      rw [hstep k (by omega), ih (by omega), Matrix.mulVec_mulVec,
        Nat.add_succ, pow_succ']
  refine ⟨h m le_rfl,?_⟩
  intro k hk
  rw [hobs k hk, h k hk.le, moments]

#print axioms temporal_step_of_exact_pack
#print axioms temporal_moments_from_steps
end RectangularH3.Krylov
