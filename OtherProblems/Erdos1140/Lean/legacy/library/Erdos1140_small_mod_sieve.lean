import FormalConjectures.ErdosProblems.«1140»
import Mathlib

/-!
A small-prime congruence obstruction for the sieve hypothesis in
Erdos1140.erdos_1140.R1.H1. This is auxiliary work, NOT a proof of H1.
No sorry/admit/extra axioms are used. Needs local Lean compilation.
-/

namespace Erdos1140Scratch

def NoSmallQuadraticRoot (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ^ 2 ≤ n → ∀ r < p,
    2 * r ^ 2 + p < n → ¬ (2 * r ^ 2 ≡ n [MOD p])

private theorem excluded_mod (n p r : ℕ) (h : NoSmallQuadraticRoot n)
    (hp : p.Prime) (hp2 : p ^ 2 ≤ n) (hr : r < p)
    (hroom : 2 * r ^ 2 + p < n) :
    n % p ≠ (2 * r ^ 2) % p := by
  intro hmod
  apply h p hp hp2 r hr hroom
  change (2 * r ^ 2) % p = n % p
  exact hmod.symm

-- For n > 199, every congruence witness r <= 3 modulo 7 has enough room.
theorem mod_seven (n : ℕ) (hn : 199 < n) (h : NoSmallQuadraticRoot n) :
    n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
  have no (r : ℕ) (hr : r ≤ 3) : n % 7 ≠ (2 * r ^ 2) % 7 := by
    have hsq : r ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hr 2
    exact excluded_mod n 7 r h (by norm_num) (by omega) (by omega) (by omega)
  have h0 : n % 7 ≠ 0 := by simpa using no 0 (by omega)
  have h1 : n % 7 ≠ 1 := by simpa using no 2 (by omega)
  have h2 : n % 7 ≠ 2 := by simpa using no 1 (by omega)
  have h4 : n % 7 ≠ 4 := by simpa using no 3 (by omega)
  have hlt : n % 7 < 7 := Nat.mod_lt _ (by omega)
  omega

-- For n > 199, every congruence witness r <= 5 modulo 11 has enough room.
theorem mod_eleven (n : ℕ) (hn : 199 < n) (h : NoSmallQuadraticRoot n) :
    n % 11 = 1 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 9 := by
  have no (r : ℕ) (hr : r ≤ 5) : n % 11 ≠ (2 * r ^ 2) % 11 := by
    have hsq : r ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left hr 2
    exact excluded_mod n 11 r h (by norm_num) (by omega) (by omega) (by omega)
  have h0 : n % 11 ≠ 0 := by simpa using no 0 (by omega)
  have h2 : n % 11 ≠ 2 := by simpa using no 1 (by omega)
  have h6 : n % 11 ≠ 6 := by simpa using no 5 (by omega)
  have h7 : n % 11 ≠ 7 := by simpa using no 3 (by omega)
  have h8 : n % 11 ≠ 8 := by simpa using no 2 (by omega)
  have h10 : n % 11 ≠ 10 := by simpa using no 4 (by omega)
  have hlt : n % 11 < 11 := Nat.mod_lt _ (by omega)
  omega

-- For n > 199, every congruence witness r <= 6 modulo 13 has enough room.
theorem mod_thirteen (n : ℕ) (hn : 199 < n) (h : NoSmallQuadraticRoot n) :
    n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 9 ∨
    n % 13 = 10 ∨ n % 13 = 12 := by
  have no (r : ℕ) (hr : r ≤ 6) : n % 13 ≠ (2 * r ^ 2) % 13 := by
    have hsq : r ^ 2 ≤ 6 ^ 2 := Nat.pow_le_pow_left hr 2
    exact excluded_mod n 13 r h (by norm_num) (by omega) (by omega) (by omega)
  have h0 : n % 13 ≠ 0 := by simpa using no 0 (by omega)
  have h2 : n % 13 ≠ 2 := by simpa using no 1 (by omega)
  have h5 : n % 13 ≠ 5 := by simpa using no 3 (by omega)
  have h6 : n % 13 ≠ 6 := by simpa using no 4 (by omega)
  have h7 : n % 13 ≠ 7 := by simpa using no 6 (by omega)
  have h8 : n % 13 ≠ 8 := by simpa using no 2 (by omega)
  have h11 : n % 13 ≠ 11 := by simpa using no 5 (by omega)
  have hlt : n % 13 < 13 := Nat.mod_lt _ (by omega)
  omega

end Erdos1140Scratch
