import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
namespace SixOnePhysicalCorrection
open scoped BigOperators Matrix
open Matrix
variable {D G C : Type*} [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
    {K : G → Type*} {J : D → Type*} [∀ d,Fintype (J d)]
abbrev Rows (G C : Type*) (K : G → Type*) := Sigma (fun g => K g × C)
noncomputable def ordinary (Y : (d : D) → (g : G) → K g → ℂ)
    (z : D → C → ℂ) : Matrix (Rows G C K) (D × G) ℂ :=
  fun p c => if c.2 = p.1 then Y c.1 p.1 p.2.1 * z c.1 p.2.2 else 0
noncomputable def full (F : (d : D) → (g : G) → J d → K g → ℂ)
    (z : D → C → ℂ) : Matrix (Rows G C K) (Sigma J) ℂ :=
  fun p c => F c.1 p.1 c.2 p.2.1 * z c.1 p.2.2
noncomputable def weights (w : (d : D) → J d → ℂ) : Matrix (Sigma J) D ℂ :=
  fun c d => if c.1 = d then w c.1 c.2 else 0
noncomputable def correction (r : D → G → ℂ) : Matrix (D × G) D ℂ :=
  fun c d => if c.1 = d then r d c.2 else 0

theorem sameThirdBlock_hR
    (Y : (d : D) → (g : G) → K g → ℂ)
    (F : (d : D) → (g : G) → J d → K g → ℂ)
    (z : D → C → ℂ) (w : (d : D) → J d → ℂ) (r : D → G → ℂ)
    (h : ∀ d g k, ∑ j, F d g j k * w d j = r d g * Y d g k) :
    ordinary Y z * correction r = full F z * weights w := by
  ext p d
  rcases p with ⟨g,k,c⟩
  simp only [Matrix.mul_apply, ordinary, correction, full, weights,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  rw [Finset.sum_eq_single d, Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single g]
    · simp only [if_true]
      calc
        _ = (∑ j, F d g j k * w d j) * z d c := by rw [h]; ring
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
    · intro g' _ hg
      simp [hg]
    · simp
  · intro d' _ hd
    simp [hd]
  · simp
  · intro d' _ hd
    simp [hd]
  · simp
end SixOnePhysicalCorrection
#print axioms SixOnePhysicalCorrection.sameThirdBlock_hR
