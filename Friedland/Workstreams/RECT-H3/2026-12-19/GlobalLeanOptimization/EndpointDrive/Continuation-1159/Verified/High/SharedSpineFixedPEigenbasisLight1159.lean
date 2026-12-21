import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

namespace RectangularH3.SharedSpine
open Matrix Module
variable {K V : Type*} [Field K] [IsAlgClosed K] [Fintype V] [DecidableEq V]

/-- Same simple-shift eigenbasis conclusion, obtained directly from the
matrix determinant at each root. No endomorphism characteristic polynomial
or Eigenspace.Charpoly import is needed. -/
theorem fixedP_simple_shift_eigenbasis_light1159 (A B : Matrix V V K)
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
  have he (i : V) : ∃ v, f.HasEigenvector (μ i) v := by
    have hh : (Matrix.scalar V (μ i) - M).det = 0 := by
      simpa only [Polynomial.IsRoot, Matrix.eval_charpoly] using hr i
    obtain ⟨w, hw, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
    have hM : M.mulVec w = μ i • w := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hz
      funext j
      have hh := congrFun hz.symm j
      simpa only [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using hh
    exact ⟨w, Module.End.mem_eigenspace_iff.mpr hM, hw⟩
  choose v hv using he
  let b := basisOfLinearIndependentOfCardEqFinrank' v
    (f.eigenvectors_linearIndependent' μ hμ v hv) (Module.finrank_fintype_fun_eq_card K).symm
  refine ⟨μ,b,hμ,?_⟩
  intro i
  have hbi : b i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ..) i
  rw [hbi]
  exact Module.End.mem_eigenspace_iff.mp (hv i).1

#print axioms fixedP_simple_shift_eigenbasis_light1159
end RectangularH3.SharedSpine
