import ModTwoCornerCert028
import ModTwoCornerCert128
import ModTwoCornerCert228
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Convert the three exact integer right inverses into honest
surjectivity of the literal 15-by-15 chart matrices, over any field of
characteristic zero. Geometric quotient elimination is separate. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
open scoped BigOperators

def evaluate (K : Type*) [Field K] (mode : Fin 3) (w : Fin 15 → K) : Fin 15 → K :=
  fun i => ∑ j : Fin 15, (coefficients mode i j : K)*w j

theorem certificate_surj (K : Type*) [Field K] [CharZero K] {mode : Fin 3} {d : ℤ}
    {A : Fin 15 → Fin 15 → ℤ} (h : ExactCertificate mode d A) (hd : d≠0) :
    Function.Surjective (evaluate K mode) := by
  intro y
  refine ⟨fun j => (d : K)⁻¹*(∑ k : Fin 15, (A j k : K)*y k),?_⟩
  funext i
  have H (k : Fin 15) :
      (∑ j : Fin 15, (coefficients mode i j : K)*(A j k : K)) =
        if i=k then (d : K) else 0 := by
    have Hh := h i k
    by_cases hh : i=k
    · rw [if_pos hh] at Hh ⊢
      exact_mod_cast Hh
    · rw [if_neg hh] at Hh ⊢
      exact_mod_cast Hh
  have hd' : (d : K)≠0 := by exact_mod_cast hd
  calc
    _ = (d : K)⁻¹*(∑ j : Fin 15, ∑ k : Fin 15, (coefficients mode i j : K)*((A j k : K)*y k)) := by
      unfold evaluate
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.mul_sum]
      ring
    _ = (d : K)⁻¹*(∑ k : Fin 15, (∑ j : Fin 15, (coefficients mode i j : K)*(A j k : K))*y k) := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    _ = y i := by
      rw [Finset.sum_eq_single i]
      · rw [H,if_pos rfl,←mul_assoc,inv_mul_cancel₀ hd',one_mul]
      · intro k hk hne
        rw [H,if_neg hne.symm,zero_mul]
      · simp

theorem corner_surjective (K : Type*) [Field K] [CharZero K] (mode : Fin 3) :
    Function.Surjective (evaluate K mode) := by
  fin_cases mode
  · exact certificate_surj K check0 (by decide)
  · exact certificate_surj K check1 (by decide)
  · exact certificate_surj K check2 (by decide)

#print axioms corner_surjective
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
