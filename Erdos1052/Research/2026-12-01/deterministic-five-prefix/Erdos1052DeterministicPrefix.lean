import Mathlib

namespace Erdos1052DeterministicPrefix

-- Arithmetic candidates only; not checked against the pinned environment.
theorem affine_step (M p Q S k r : ℕ)
    (h : M * p = Q + S) (hs : p + 1 = k * r) :
    (M * k) * r = Q + (S + M) := by
  calc
    (M * k) * r = M * (k * r) := Nat.mul_assoc _ _ _
    _ = M * (p + 1) := by rw [← hs]
    _ = Q + (S + M) := by rw [Nat.mul_add, Nat.mul_one, h, Nat.add_assoc]

theorem affine_offset_lt (S M k : ℕ) (hS : S < M) (hk : 2 ≤ k) :
    S + M < M * k := by
  have h : M * 2 ≤ M * k := Nat.mul_le_mul_left M hk
  omega

theorem divided_state_bound (S D C U R : ℕ)
    (hD : 0 < D) (hS : S < D * U) (hR : D * R = 1 + C * S)
    (hC : 0 < C) : R ≤ C * U := by
  by_contra h
  have h1 : C * S + 1 ≤ C * (D * U) := by
    have h2 : C * (S + 1) ≤ C * (D * U) :=
      Nat.mul_le_mul_left C (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have h2 : D * (C * U + 1) ≤ D * R := Nat.mul_le_mul_left D (by omega)
  rw [Nat.mul_add, Nat.mul_one, hR] at h2
  have h3 : D * (C * U) = C * (D * U) := by ac_rfl
  omega

#print axioms affine_step
#print axioms affine_offset_lt
#print axioms divided_state_bound

end Erdos1052DeterministicPrefix
