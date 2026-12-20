import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Complex.Basic

namespace RectangularH3.LowDeficit
open Module Polynomial

/-- HIGHER §3: get the eigenbasis from the actual block difference A,
not from a diagonal replacement of A. The open condition is only its
characteristic polynomial having simple roots. -/
theorem higher_edge_actual_eigenbasis
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (A : Module.End ℂ Y) (split : A.charpoly.Splits) (simple : A.charpoly.Separable) :
    ∃ v : Basis (Fin (finrank ℂ Y)) ℂ Y, ∃ eig : Fin (finrank ℂ Y) → ℂ,
      Function.Injective eig ∧ ∀ j, A (v j) = eig j • v j := by
  classical
  let F := A.charpoly.roots.toFinset
  have hc : Fintype.card ↥F = finrank ℂ Y := by
    rw [Fintype.card_coe]
    change A.charpoly.roots.toFinset.card = _
    rw [Multiset.toFinset_card_of_nodup (nodup_roots simple),
      ← split.natDegree_eq_card_roots,A.charpoly_natDegree]
  let E : Fin (finrank ℂ Y) ≃ ↥F :=
    (finCongr hc.symm).trans (Fintype.equivFin ↥F).symm
  let eig : Fin (finrank ℂ Y) → ℂ := fun j => (E j).val
  have hi : Function.Injective eig := Subtype.val_injective.comp E.injective
  have hEig (j) : A.HasEigenvalue (eig j) := by
    apply (A.hasEigenvalue_iff_isRoot_charpoly (eig j)).mpr
    exact (mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp (E j).property)
  choose v hv using fun j => (hEig j).exists_hasEigenvector
  have hLin : LinearIndependent ℂ v := A.eigenvectors_linearIndependent' eig hi v hv
  let b := basisOfLinearIndependentOfCardEqFinrank' v hLin (Fintype.card_fin _)
  refine ⟨b,eig,hi,fun j => ?_⟩
  change A ((basisOfLinearIndependentOfCardEqFinrank' v hLin (Fintype.card_fin _)) j) = _
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact (hv j).apply_eq_smul

#print axioms higher_edge_actual_eigenbasis
end RectangularH3.LowDeficit
