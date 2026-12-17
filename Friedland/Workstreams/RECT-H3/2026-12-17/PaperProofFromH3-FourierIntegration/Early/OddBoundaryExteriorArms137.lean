import OddBoundaryFiveColumns137
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! BOUNDARY two-dimensional block: identify all scalar tests with the
actual contractions of the first/third vectors in exterior second arms. -/
namespace RectangularH3.OddBoundary137

open scoped BigOperators Matrix

private def xRows (f : FiveRows) (j : ℕ) : Fin 5 → ℂ :=
  ![f.b j,f.f₁ j,f.f₂ j,f.f₃ j,f.f₄ j]

private def U₁ : Fin 5 → ℂ := ![1,1,0,1,1]
private def U₂ (lam : ℂ) : Fin 5 → ℂ := ![lam,0,1,1,-1]

/-- At one coordinate of the third vector `z`, contraction of a residual
with the first marking vector `x`, leaving the two second coordinates. -/
private def contract (lam : ℂ) (f : FiveRows) (x : Fin 5 → ℂ) (j : ℕ) : ℂ × ℂ :=
  (∑ i, x i*U₁ i*xRows f j i, ∑ i, x i*U₂ lam i*xRows f j i)

private theorem contract_formula (lam : ℂ) (f : FiveRows) (x : Fin 5 → ℂ) (j : ℕ) :
    contract lam f x j =
      (x 0*f.b j + x 1*f.f₁ j + x 3*f.f₃ j + x 4*f.f₄ j,
       x 0*lam*f.b j + x 2*f.f₂ j + x 3*f.f₃ j - x 4*f.f₄ j) := by
  apply Prod.ext <;>
    simp [contract, Fin.sum_univ_succ, U₁, U₂, xRows] <;> ring

/-- The two even-site tests *are* the exterior tests at the stated first
vectors. Both use the singleton third coordinate vector. -/
theorem even_site_as_exterior (lam : ℂ) (f : FiveRows) (i : ℕ) :
    EvenSite lam f i ↔
      contract lam f ![1,eps i,eps i,0,0] (2*i)=(0,0) ∧
      contract lam f ![0,0,0,1,1] (2*i)=(0,0) := by
  simp [contract_formula,EvenSite,Prod.mk.injEq,and_assoc]

/-- The two analogous actual exterior tests for an odd site. -/
theorem odd_site_as_exterior (lam : ℂ) (f : FiveRows) (i : ℕ) :
    OddSite lam f i ↔
      contract lam f ![0,1,1,0,0] (2*i+1)=(0,0) ∧
      contract lam f ![1,0,0,-1,1/3] (2*i+1)=(0,0) := by
  rw [contract_formula,contract_formula]
  simp [OddSite,Prod.mk.injEq,div_eq_mul_inv,mul_comm,sub_eq_add_neg,and_assoc]

/-- A chord uses the single third vector equal to the sum of the three
consecutive coordinate vectors. Hence its two equations come from one
actual label, not two independently chosen rows. -/
theorem chord_as_one_exterior (lam : ℂ) (f : FiveRows) (i : ℕ) :
    Chord lam f i ↔
      let x : Fin 5 → ℂ := ![1,-eps i,eps i,1,1]
      (contract lam f x (2*i)).1 + (contract lam f x (2*i+1)).1 +
        (contract lam f x (2*i+2)).1=0 ∧
      (contract lam f x (2*i)).2 + (contract lam f x (2*i+1)).2 +
        (contract lam f x (2*i+2)).2=0 := by
  dsimp only
  simp [contract_formula, ← sub_eq_add_neg]
  rfl

#print axioms even_site_as_exterior
#print axioms odd_site_as_exterior
#print axioms chord_as_one_exterior
end RectangularH3.OddBoundary137
