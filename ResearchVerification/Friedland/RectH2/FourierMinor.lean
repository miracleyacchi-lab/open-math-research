import Mathlib

/-! cdf0c916 §2; 2c864453 §2(a). The final coefficient argument
for the shared-displacement cyclic Fourier minor. The unique minimum
must be supplied by the finite periodic uncrossing proof; it is not
asserted here for arbitrary matrices. Independent initial focused-check candidate. -/
namespace ResearchVerification.Friedland.RectH2.FourierMinor

open Polynomial
open scoped BigOperators

variable {I : Type*}

/-- Columns index inputs, rows index outputs. `d` is the lifted
nonnegative displacement of that edge. Forbidden edges are zero. -/
noncomputable def band (allowed : I → I → Prop) [DecidableRel allowed] (d : I → I → ℕ)
    (W : ℕ) : Matrix I I ℂ[X] :=
  fun i j => if allowed i j then X ^ (W * d i j + d i j ^ 2) else 0

variable [Fintype I]

def cost (d : I → I → ℕ) (W : ℕ) (s : Equiv.Perm I) : ℕ :=
  ∑ j : I, (W * d (s j) j + d (s j) j ^ 2)

/-- The unsigned Leibniz product is a single monomial on a permitted
matching and is zero on a forbidden one. -/
theorem matching_product (allowed : I → I → Prop) [DecidableRel allowed] (d : I → I → ℕ)
    (W : ℕ) (s : Equiv.Perm I) :
    (∏ j : I, band allowed d W (s j) j) =
      if (∀ j, allowed (s j) j) then X ^ cost d W s else 0 := by
  classical
  by_cases h : ∀ j, allowed (s j) j
  · rw [if_pos h]
    calc
      _ = ∏ j : I, (X : ℂ[X]) ^ (W * d (s j) j + d (s j) j ^ 2) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [band, if_pos (h j)]
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [band, if_neg hj]

variable [DecidableEq I]

/-- A uniquely cheapest permitted matching contributes its sign to
that exact coefficient of the determinant. Every other permutation
is either forbidden or contributes at strictly higher degree. -/
theorem coeff_det_of_unique_min (allowed : I → I → Prop) [DecidableRel allowed]
    (d : I → I → ℕ) (W : ℕ) (s₀ : Equiv.Perm I)
    (h₀ : ∀ j, allowed (s₀ j) j)
    (hmin : ∀ s : Equiv.Perm I, s ≠ s₀ →
      (∀ j, allowed (s j) j) → cost d W s₀ < cost d W s) :
    (band allowed d W).det.coeff (cost d W s₀) =
      ((Equiv.Perm.sign s₀ : ℤ) : ℂ) := by
  classical
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  have hterm (s : Equiv.Perm I) :
      (((Equiv.Perm.sign s : ℤ) : ℂ[X]) *
        ∏ j : I, band allowed d W (s j) j).coeff (cost d W s₀) =
      if (∀ j, allowed (s j) j) ∧ cost d W s₀ = cost d W s
      then ((Equiv.Perm.sign s : ℤ) : ℂ) else 0 := by
    have hc : ((Equiv.Perm.sign s : ℤ) : ℂ[X]) =
        C ((Equiv.Perm.sign s : ℤ) : ℂ) := by simp
    rw [hc, matching_product]
    by_cases hs : ∀ j, allowed (s j) j
    · rw [if_pos hs, Polynomial.coeff_C_mul_X_pow]
      simp only [hs, true_and]
    · simp [hs]
  simp_rw [hterm]
  rw [Finset.sum_eq_single s₀]
  · simp [h₀]
  · intro s _ hs
    by_cases ha : ∀ j, allowed (s j) j
    · simp [ha, ne_of_lt (hmin s hs ha)]
    · simp [ha]
  · simp

/-- In particular the shared coefficient specialization has a
nonzero determinant polynomial. This does not assume independent
entries, only the matching uniqueness proved in the paper. -/
theorem det_ne_zero_of_unique_min (allowed : I → I → Prop) [DecidableRel allowed]
    (d : I → I → ℕ) (W : ℕ) (s₀ : Equiv.Perm I)
    (h₀ : ∀ j, allowed (s₀ j) j)
    (hmin : ∀ s : Equiv.Perm I, s ≠ s₀ →
      (∀ j, allowed (s j) j) → cost d W s₀ < cost d W s) :
    (band allowed d W).det ≠ 0 := by
  intro hz
  have h := coeff_det_of_unique_min allowed d W s₀ h₀ hmin
  rw [hz, Polynomial.coeff_zero] at h
  have hn : (Equiv.Perm.sign s₀ : ℤ) ≠ 0 := Units.ne_zero _
  exact (Int.cast_ne_zero.mpr hn : ((Equiv.Perm.sign s₀ : ℤ) : ℂ) ≠ 0) h.symm

#print axioms matching_product
#print axioms coeff_det_of_unique_min
#print axioms det_ne_zero_of_unique_min
end ResearchVerification.Friedland.RectH2.FourierMinor
