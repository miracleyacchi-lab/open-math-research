import Mathlib

/- Arithmetic candidates only; kernel execution is not claimed. -/
namespace Erdos1052DivisibilityRay

theorem multiplier_mod_one {r d k : ℕ} (hr : 1 < r)
    (hd : (2 : ℕ)^d % r = 1) : (2 : ℕ)^(d*k) % r = 1 := by
  have hm : (2 : ℕ)^d ≡ 1 [MOD r] := by
    change (2 : ℕ)^d % r = 1 % r
    simpa [Nat.mod_eq_of_lt hr] using hd
  have hp := hm.pow k
  change ((2 : ℕ)^d)^k % r = (1 : ℕ)^k % r at hp
  simpa [pow_mul, Nat.mod_eq_of_lt hr] using hp

theorem step_mod {r m p q : ℕ} (hr : 1 < r) (hm : m % r = 1)
    (he : q + 1 = m*p) : (q+1) % r = p % r := by
  rw [he, Nat.mul_mod, hm, one_mul, Nat.mod_mod]

theorem strict_residue_step {r m p q : ℕ} (hr : 1 < r)
    (hm : m % r = 1) (he : q+1 = m*p) (hp : 0 < p % r) :
    q % r + 1 = p % r := by
  have h := step_mod hr hm he
  have h' : (q % r + 1) % r = p % r := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr] at h
    exact h
  have hq : q % r < r := Nat.mod_lt _ (by omega)
  by_cases hlt : q % r + 1 < r
  · simpa [Nat.mod_eq_of_lt hlt] using h'
  · have heq : q % r + 1 = r := by omega
    rw [heq, Nat.mod_self] at h'
    omega

theorem length_of_residue_descent {r n : ℕ} {s : ℕ → ℕ}
    (hs : s 0 < r) (hstep : ∀ j < n, s (j+1)+1 = s j) : n < r := by
  have h : ∀ j ≤ n, s j + j = s 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hi := ih (by omega)
      have hh := hstep j (by omega)
      omega
  have hn := h n (by omega)
  omega

#print axioms multiplier_mod_one
#print axioms step_mod
#print axioms strict_residue_step
#print axioms length_of_residue_descent
end Erdos1052DivisibilityRay
