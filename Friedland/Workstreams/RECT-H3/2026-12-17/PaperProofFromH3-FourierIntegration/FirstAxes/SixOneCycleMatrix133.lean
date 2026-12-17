import SixOneBinDegree133
import Mathlib.Data.Matrix.Mul

/-! The concrete G49A §1.2 weighted permutation matrix generates exactly
the coordinate equations used in the verified cyclic degree bound. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Polynomial
noncomputable section
variable {F : Type*} [Field F] {I : Type*} [Fintype I] [DecidableEq I]

def binH (σ : Equiv.Perm I) (u : I → F) (e : I → ℕ) :
    Matrix I I (Polynomial F) :=
  (1 : Matrix I I (Polynomial F)) + Matrix.of (fun i j => if σ j = i then C (u j)*X^(e j) else 0)

theorem binH_apply (σ : Equiv.Perm I) (u : I → F) (e : I → ℕ)
    (g : I → Polynomial F) (j : I) :
    (binH σ u e).mulVec g (σ j) = g (σ j) + C (u j)*X^(e j)*g j := by
  classical
  rw [binH, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h (i : I) : (if σ i=σ j then C (u i)*X^(e i) else 0)*g i =
      if i=j then C (u i)*X^(e i)*g i else 0 := by
    simp [σ.injective.eq_iff, ite_mul]
  simp_rw [h]
  simp

theorem binH_degree (σ : Equiv.Perm I) (u : I → F) (e : I → ℕ)
    (hu : ∀ i, u i≠0) (he : ∀ i, 0<e i) (g : I → Polynomial F)
    {n : ℕ} (hn : 0<n) (hf : ∀ i, ((binH σ u e).mulVec g i).natDegree<n) :
    ∀ i, g i=0 ∨ (g i).natDegree + e i < n :=
  cyclic_bin_degree σ u e hu he ((binH σ u e).mulVec g) g hn hf (binH_apply σ u e g)

#print axioms binH_apply
#print axioms binH_degree
end
end RectangularH3.FirstAxes.SixOne
