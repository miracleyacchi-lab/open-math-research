import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.SharedSpine
open Matrix Function

def firstBatchRestrictedCovector
    {K D : Type} [Field K] [DecidableEq D] {t : ℕ} (h : D → ℕ) (lam : Fin t → K)
    (p : D × Fin t) (q : Sigma fun g => Fin (h g)) : K :=
  if p.1 = q.1 then lam p.2 ^ q.2.val else 0

theorem firstBatchRestrictedCovectors_independent
    {K D : Type} [Field K] [Fintype D] [DecidableEq D] {t : ℕ}
    (h : D → ℕ) (lam : Fin t → K) (hlam : Injective lam) (ht : ∀ g, t ≤ h g) :
    LinearIndependent K (firstBatchRestrictedCovector h lam) := by
  classical
  let B := Matrix.vandermonde lam
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hlam))
  have hLI := Matrix.linearIndependent_rows_of_isUnit hB
  rw [Fintype.linearIndependent_iff] at hLI ⊢
  intro c hc
  rintro ⟨g,r⟩
  apply hLI (fun i => c (g,i)) ?_ r
  funext j
  have hj := congrFun hc ⟨g,Fin.castLE (ht g) j⟩
  simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    firstBatchRestrictedCovector,Fin.val_castLE] at hj
  rw [Finset.sum_eq_single g] at hj
  · simpa [B, Matrix.row, Matrix.vandermonde_apply] using hj
  · intro d _ hne
    simp [hne]
  · intro hg
    exact (hg (Finset.mem_univ g)).elim

#print axioms firstBatchRestrictedCovectors_independent
end RectangularH3.SharedSpine
