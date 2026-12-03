import Mathlib

/-! Auxiliary arithmetic for the constant-multiplier compression argument.
These declarations do not assert the original H2 or the S-unit theorem.
-/
namespace E1052RunCompression

def affine (m : ℤ) : ℕ → ℤ → ℤ
  | 0, x => x
  | n + 1, x => m * affine m n x - 1

theorem affine_closed (m x : ℤ) (n : ℕ) :
    (m - 1) * affine m n x = m ^ n * ((m - 1) * x - 1) + 1 := by
  induction n with
  | zero => simp [affine]
  | succ n ih =>
    simp only [affine, pow_succ]
    calc
      (m - 1) * (m * affine m n x - 1) =
          m * ((m - 1) * affine m n x) - (m - 1) := by ring
      _ = m ^ n * m * ((m - 1) * x - 1) + 1 := by rw [ih]; ring

theorem affine_mod_one (m d x : ℤ) (n : ℕ) (hm : d ∣ m - 1) :
    d ∣ affine m n x - (x - (n : ℤ)) := by
  induction n with
  | zero => simp [affine]
  | succ n ih =>
    obtain ⟨u, hu⟩ := hm
    obtain ⟨v, hv⟩ := ih
    refine ⟨v + u * affine m n x, ?_⟩
    calc
      affine m (n + 1) x - (x - ((n + 1 : ℕ) : ℤ)) =
          (affine m n x - (x - (n : ℤ))) + (m - 1) * affine m n x := by
            simp only [affine, Nat.cast_succ]
            ring
      _ = d * (v + u * affine m n x) := by rw [hu, hv]; ring

theorem affine_hit (m d x : ℤ) (n : ℕ) (hm : d ∣ m - 1)
    (hx : d ∣ x - (n : ℤ)) : d ∣ affine m n x := by
  obtain ⟨u, hu⟩ := affine_mod_one m d x n hm
  obtain ⟨v, hv⟩ := hx
  refine ⟨u + v, ?_⟩
  calc
    affine m n x = (affine m n x - (x - (n : ℤ))) + (x - (n : ℤ)) := by ring
    _ = d * (u + v) := by rw [hu, hv]; ring

theorem small_multiple_zero (d z : ℤ) (hd : 0 < d) (hsmall : |z| < d)
    (hdiv : d ∣ z) : z = 0 := by
  obtain ⟨k, hk⟩ := hdiv
  by_contra hn
  have hk0 : k ≠ 0 := by
    intro h
    apply hn
    rw [hk, h, mul_zero]
  have hka : (1 : ℤ) ≤ |k| := by
    have hp : 0 < |k| := abs_pos.mpr hk0
    omega
  rw [hk, abs_mul, abs_of_pos hd] at hsmall
  nlinarith only [hsmall, mul_le_mul_of_nonneg_left hka hd.le]

theorem gap_forces_zero (d z w : ℤ) (hd : 0 < d) (hsmall : |z| < d)
    (hdiv : d ∣ w) (hsum : z + w = 0) : z = 0 := by
  apply small_multiple_zero d z hd hsmall
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨-k, ?_⟩
  rw [mul_neg, ← hk]
  omega

theorem exponent_separation (E u v S L C : ℕ) (hv : v ≤ S)
    (hbudget : L * S ≤ E) (hL : 2 ≤ L) (hratio : E + u ≤ v + C) :
    E ≤ 2 * C := by
  have h2 : 2 * S ≤ E := (Nat.mul_le_mul_right S hL).trans hbudget
  omega

theorem anchor_bound (δ M T r z B : ℚ) (hM : 0 < M) (hB : 0 < B)
    (hr : 0 < r) (hblock : δ * (M * B) ≤ z)
    (hcut : z * r ≤ M * T) (hT : T ≤ 3 * B) : δ * r ≤ 3 := by
  by_contra! hn
  have hh : 0 < (δ * r - 3) * (M * B) :=
    mul_pos (sub_pos.mpr hn) (mul_pos hM hB)
  nlinarith only [hh, mul_le_mul_of_nonneg_right hblock hr.le,
    hcut, mul_le_mul_of_nonneg_left hT hM.le]

#print axioms affine_closed
#print axioms affine_mod_one
#print axioms affine_hit
#print axioms small_multiple_zero
#print axioms gap_forces_zero
#print axioms exponent_separation
#print axioms anchor_bound

end E1052RunCompression
