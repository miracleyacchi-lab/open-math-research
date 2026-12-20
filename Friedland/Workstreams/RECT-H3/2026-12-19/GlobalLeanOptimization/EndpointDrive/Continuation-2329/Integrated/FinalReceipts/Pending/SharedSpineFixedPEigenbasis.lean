import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

namespace RectangularH3.SharedSpine
open Matrix Module
variable {K V : Type*} [Field K] [IsAlgClosed K] [Fintype V] [DecidableEq V]

/-- Select a literal basis for all genuine new-row products. -/
theorem fixedP_simple_shift_eigenbasis (A B : Matrix V V K)
    (hs : (A-B).charpoly.Separable) :
    ∃ (μ : V → K) (v : Basis V K (V → K)), Function.Injective μ ∧
      ∀ i, (A-B) *ᵥ v i = μ i • v i := by
  classical
  let M := A-B
  let f : Module.End K (V → K) := M.toLin'
  let s := M.charpoly.roots.toFinset
  have hcard : Fintype.card V = Fintype.card s := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  let e : V ≃ s := Fintype.equivOfCardEq hcard
  let μ : V → K := fun i => e i
  have hμ : Function.Injective μ := Subtype.coe_injective.comp e.injective
  have hr i : M.charpoly.IsRoot (μ i) :=
    (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property)
  have hf : f.charpoly = M.charpoly := Matrix.charpoly_toLin' M
  have he (i : V) : ∃ v, f.HasEigenvector (μ i) v := by
    have hh : f.charpoly.IsRoot (μ i) := by rw [hf]; exact hr i
    exact ((f.hasEigenvalue_iff_isRoot_charpoly (μ i)).mpr hh).exists_hasEigenvector
  choose v hv using he
  let b := basisOfLinearIndependentOfCardEqFinrank' v
    (f.eigenvectors_linearIndependent' μ hμ v hv) (Module.finrank_fintype_fun_eq_card K).symm
  refine ⟨μ,b,hμ,?_⟩
  intro i
  have hbi : b i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ..) i
  rw [hbi]
  exact Module.End.mem_eigenspace_iff.mp (hv i).1

#print axioms fixedP_simple_shift_eigenbasis
end RectangularH3.SharedSpine
