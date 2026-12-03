import Mathlib

/-!
Arithmetic core for the explicit unary-run bound in the accompanying README.
Candidate file: no Lean executable was available in the generating environment.
This file is not a proof of original H2 and must be compiled before reuse.
-/
namespace Erdos1052ExplicitRunArithmetic

/-- The residual update at a unary parent, with the other roots fixed. -/
theorem residual_step (A B Q p N m p' N' r r' : ℤ)
    (hp : p' = m * p - 1) (hN : N' = m * N)
    (hr : r = A * Q * p - B * N)
    (hr' : r' = A * Q * p' - B * N') :
    r' + A * Q = m * r := by
  rw [hr', hp, hN, hr]
  ring

/-- Positive bounded residuals give a bound for every multiplier. -/
theorem multiplier_bound (m r r' c D : ℤ)
    (hm : 0 ≤ m) (hr : 1 ≤ r) (hn : r' ≤ D)
    (heq : r' + c = m * r) : m ≤ D + c := by
  have h : m * 1 ≤ m * r := mul_le_mul_of_nonneg_left hr hm
  rw [mul_one, ← heq] at h
  linarith

/-- Removing the 2-part of a positive odd-normalized state is unique. -/
theorem pow_two_odd_unique (i j u v : ℕ)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (he : 2 ^ i * u = 2 ^ j * v) : i = j ∧ u = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      simp only [pow_zero, one_mul] at he
      exact ⟨rfl, he⟩
    | succ j =>
      have h : u = 2 * (2 ^ j * v) := by
        calc
          u = 2 ^ (j + 1) * v := by simpa using he
          _ = 2 * (2 ^ j * v) := by rw [pow_succ]; ring
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have h : 2 * (2 ^ i * u) = v := by
        calc
          2 * (2 ^ i * u) = 2 ^ (i + 1) * u := by rw [pow_succ]; ring
          _ = v := by simpa using he
      omega
    | succ j =>
      have h : 2 * (2 ^ i * u) = 2 * (2 ^ j * v) := by
        calc
          2 * (2 ^ i * u) = 2 ^ (i + 1) * u := by rw [pow_succ]; ring
          _ = 2 ^ (j + 1) * v := he
          _ = 2 * (2 ^ j * v) := by rw [pow_succ]; ring
      have hh : 2 ^ i * u = 2 ^ j * v := by omega
      obtain ⟨hij, huv⟩ := ih j hh
      exact ⟨congrArg Nat.succ hij, huv⟩

end Erdos1052ExplicitRunArithmetic
