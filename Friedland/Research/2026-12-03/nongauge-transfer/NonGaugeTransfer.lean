import Mathlib

/-! Algebraic helper candidates for the non-gauge transfer proof.
These statements isolate the adjustment step. They do not formalize the
geometric rank argument or prove Friedland's conjecture. -/

namespace NonGaugeTransfer

variable {K V Y : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

/-- An affine extension can be adjusted to lie in the kernel exactly when
its obstruction is in the image of the space of adjustments. -/
theorem adjust_iff (L : V →ₗ[K] Y) (A : Submodule K V) (g : V) :
    (∃ w : V, w ∈ A ∧ L (g + w) = 0) ↔
    ∃ w : V, w ∈ A ∧ L w = -L g := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    have hh : L g + L w = 0 := by simpa only [map_add] using h
    calc
      L w = -L g + (L g + L w) := by abel
      _ = -L g := by rw [hh, add_zero]
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, by rw [map_add, h, add_neg_cancel]⟩

/-- Exact splitting compatibility for two subspaces after a common set of
linear evaluations. -/
theorem split_adjust_iff (L : V →ₗ[K] Y) (P Q : Submodule K V)
    (u v : V) (hu : u ∈ P) (hv : v ∈ Q) (hzero : L (u + v) = 0) :
    (∃ p : V, ∃ q : V, p ∈ P ∧ q ∈ Q ∧ L p = 0 ∧ L q = 0 ∧
      p + q = u + v) ↔
    ∃ w : V, w ∈ P ∧ w ∈ Q ∧ L w = L u := by
  constructor
  · rintro ⟨p, q, hp, hq, hlp, _, hpq⟩
    have heq : u - p = q - v := by
      calc
        u - p = (u + v) - p - v := by abel
        _ = (p + q) - p - v := by rw [hpq]
        _ = q - v := by abel
    refine ⟨u - p, P.sub_mem hu hp, ?_, ?_⟩
    · rw [heq]
      exact Q.sub_mem hq hv
    · rw [map_sub, hlp, sub_zero]
  · rintro ⟨w, hwp, hwq, hlw⟩
    refine ⟨u - w, v + w, P.sub_mem hu hwp, Q.add_mem hv hwq, ?_, ?_, ?_⟩
    · rw [map_sub, hlw, sub_self]
    · rw [map_add, hlw, add_comm]
      simpa only [map_add] using hzero
    · abel

/-- The row-mask condition, assuming the required exact image statement.
The hard geometric obligation is the hypothesis `himage`. -/
theorem mask_adjust_iff {I : Type*} (L : V →ₗ[K] (I → K))
    (A : Submodule K V) (S : Set I) (g : V)
    (himage : ∀ y : I → K,
      (∃ w : V, w ∈ A ∧ L w = y) ↔ ∀ i ∈ S, y i = 0) :
    (∃ w : V, w ∈ A ∧ L (g + w) = 0) ↔
    ∀ i ∈ S, L g i = 0 := by
  rw [adjust_iff, himage]
  simp only [Pi.neg_apply, neg_eq_zero]

/-- Arithmetic: the perfect-format family has the expected dimension. -/
theorem perfect_budget (a b s k u l : ℕ)
    (hs : s = (k + 1) * u) (hab : a * b = (2*k + 1) * (l + u)) :
    ((2*k+1)*l) * (s + (k+1)*l) = a*b*((k+1)*l) := by
  rw [hs, hab]
  ring

end NonGaugeTransfer
