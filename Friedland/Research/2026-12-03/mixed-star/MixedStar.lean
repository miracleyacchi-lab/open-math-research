import Mathlib

/-! Uncompiled helper candidates for the mathematical manuscript.
Not a proof file for the official Friedland conjecture. -/
namespace FriedlandMixedStar

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The exact two-factor normalization at a receiver's own marks. -/
theorem normalize_both (H : V →ₗ[K] W →ₗ[K] K)
    (x u : V) (y v : W) (e : K)
    (hx : ∀ w, H x w = 0) (hy : ∀ z, H z y = 0) :
    H (x + e • u) (y + e • v) = e ^ 2 * H u v := by
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hx, hy, smul_eq_mul, pow_two, mul_assoc]

/-- One vanishing factor gives one exact power of the parameter. -/
theorem normalize_x (H : V →ₗ[K] W →ₗ[K] K)
    (x u : V) (y : W) (e : K) (hx : ∀ w, H x w = 0) :
    H (x + e • u) y = e * H u y := by
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hx, smul_eq_mul]

theorem normalize_y (H : V →ₗ[K] W →ₗ[K] K)
    (x : V) (y v : W) (e : K) (hy : ∀ z, H z y = 0) :
    H x (y + e • v) = e * H x v := by
  simp [map_add, map_smul, hy, smul_eq_mul]

theorem divide_two_powers (e t : K) (he : e ≠ 0) :
    e ^ 2 * t = 0 ↔ t = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ he)
  · intro h
    simp [h]

/-- With the off-target terms zero, the two diagonal tests suffice. -/
theorem diagonal_kernel {Y Z : Type*} [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (A : V →ₗ[K] Y) (B : W →ₗ[K] Z)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (x : V) (y : W) (hx : A x = 0) (hy : B y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply hA
    simpa using hx
  · apply hB
    simpa using hy

def raw (a b r m : ℤ) : ℤ := (a-m)*(b-m)-(r-m)

theorem band_deficits (a b : ℤ) :
    raw a b ((a-3)*(b-3)) 2 = a+b-3 ∧
    raw a b ((a-3)*(b-3)) 3 = 3 := by
  unfold raw
  constructor <;> ring

theorem perfect_band (a b l r c : ℤ)
    (hr : r = (a-3)*(b-3))
    (hl : r = 3*l*(a+b-3))
    (hc : c = l*(a+b-2)) :
    r*(a+b+c-2) = a*b*c := by
  have hD : a*b = (l+1)*3*(a+b-3) := by
    calc
      a*b = r + 3*(a+b-3) := by rw [hr]; ring
      _ = (l+1)*3*(a+b-3) := by rw [hl]; ring
  rw [hc]
  calc
    r*(a+b+l*(a+b-2)-2) =
      (3*l*(a+b-3))*(a+b+l*(a+b-2)-2) := by rw [← hl]
    _ = ((l+1)*3*(a+b-3))*(l*(a+b-2)) := by ring
    _ = a*b*(l*(a+b-2)) := by rw [← hD]

theorem bin_budget (u x : ℤ) : 2+4*x+2*(u-2*x) = 2+2*u := by ring

theorem strip_budget (u x : ℤ) (hx : 0 ≤ x) :
    3*x+2*(u-2*x+1) ≤ 2*u+2 := by linarith

theorem family_identity (l : ℤ) :
    ((3*l+4)-3)*((9*l^2+12*l+3)-3) =
      3*l*((3*l+4)+(9*l^2+12*l+3)-3) := by ring

end FriedlandMixedStar
