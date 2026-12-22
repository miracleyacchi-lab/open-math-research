import X2OrderedRectangularLift0945
import Mathlib.Data.Matrix.Block

namespace RectangularH3.X2
open Matrix MvPolynomial

/-- The first specialization of the actual short-branch matrix is a
direct sum over physical receivers. Once the literal local columns have
been identified, no enumeration of mixed minors is needed: the same
local menus supply the zero conormal kernel required by ordered restore. -/
theorem hall_physical_zero_blocks1818
    {K G : Type*} [Field K] [Fintype G] [DecidableEq G]
    {I J : G→Type*} [∀ g,Fintype (I g)] [∀ g,Fintype (J g)]
    (R : Matrix (Σ g,I g) (Σ g,J g) (MvPolynomial (Fin 3) K))
    (L₀ : ∀ g, Matrix (I g) (J g) K)
    (hDiag : ∀ g i j, eval 0 (R ⟨g,i⟩ ⟨g,j⟩) = L₀ g i j)
    (hOff : ∀ g k (_h : g≠k) i j, eval 0 (R ⟨g,i⟩ ⟨k,j⟩) = 0)
    (hLocal : ∀ g, Function.Injective (L₀ g).transpose.mulVec) :
    Function.Injective (R.map (eval 0)).transpose.mulVec := by
  classical
  have hR : R.map (eval 0) = blockDiagonal' L₀ := by
    ext ⟨g,i⟩ ⟨k,j⟩
    by_cases h : g=k
    · subst k
      simpa only [Matrix.map_apply,blockDiagonal'_apply_eq] using hDiag g i j
    · simpa only [Matrix.map_apply,blockDiagonal'_apply_ne L₀ i j h] using hOff g k h i j
  rw [hR,blockDiagonal'_transpose]
  have hRead (v : (Σ g,I g)→K) (g : G) (j : J g) :
      ((blockDiagonal' (fun k => (L₀ k).transpose)).mulVec v) ⟨g,j⟩ =
        ((L₀ g).transpose.mulVec (fun i => v ⟨g,i⟩)) j := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma]
    rw [Finset.sum_eq_single g]
    · simp only [blockDiagonal'_apply_eq]
    · intro k _ hk
      simp only [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk),zero_mul,Finset.sum_const_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  intro u v huv
  funext gi
  obtain ⟨g,i⟩ := gi
  have hEq : (L₀ g).transpose.mulVec (fun j => u ⟨g,j⟩) =
      (L₀ g).transpose.mulVec (fun j => v ⟨g,j⟩) := by
    funext j
    rw [← hRead u g j, ← hRead v g j, huv]
  exact congrFun (hLocal g hEq) i

#print axioms hall_physical_zero_blocks1818
end RectangularH3.X2
