import X2CotypeSourceBasis1419
import X2CotypeFullOutSource1444
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace RectangularH3.X2
open Matrix Module

universe v
variable {K F A D : Type v} [Field K]
  [Fintype F] [DecidableEq F] [Fintype A]

private theorem cotype_matrix_of_basis_det1521 (b : Basis F K (F → K)) :
    (show Matrix F F K from fun i j => b j i).det ≠ 0 := by
  let S : Matrix F F K := fun i j => b j i
  have he : S.mulVec = b.equivFun.symm := by
    funext x i
    rw [Basis.equivFun_symm_apply]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec, dotProduct,S,mul_comm]
  have hu : IsUnit S := Matrix.mulVec_injective_iff_isUnit.mp (he.symm ▸ b.equivFun.symm.injective)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero

/-- Choose genuine complement columns in the exact Out preimage and complete
the same retained source frame to an invertible matrix. The first two
column blocks are the given W and cleared Dstar·WP, without replacing
either by a convenient basis. -/
theorem x2_cotype_actual_source_completion1521
    (W₀ : Matrix F A K) (W₁ : Matrix A D K) (d : F → K)
    (W O : Submodule K (F → K))
    (hW : ∀ i,(W₀.col i) ∈ W)
    (hO : ∀ i,((diagonal d * (W₀*W₁)).col i) ∈ O)
    (hw : LinearIndependent K W₀.col)
    (hu : LinearIndependent K (diagonal d * (W₀*W₁)).col)
    (hDis : Disjoint W O) :
    ∃ (U E : Type v) (RO : Matrix F U K) (RR : Matrix F E K)
      (e : F ≃ A ⊕ (D ⊕ U) ⊕ E),
      ((cotypeFullOutSource1444 W₀ W₁ d RO RR).submatrix id e).det ≠ 0 ∧
      (∀ j, RO.col j ∈ O) := by
  classical
  let w (i : A) : W := ⟨W₀.col i,hW i⟩
  let u (i : D) : O := ⟨(diagonal d * (W₀*W₁)).col i,hO i⟩
  have hw' : LinearIndependent K w := by
    apply LinearIndependent.of_comp W.subtype
    exact hw
  have hu' : LinearIndependent K u := by
    apply LinearIndependent.of_comp O.subtype
    exact hu
  obtain ⟨U,E,bO,b,hD,hA,hB⟩ := x2_cotype_source_basis1419 W O w u hw' hu' hDis
  let : Fintype ((A ⊕ (D ⊕ U)) ⊕ E) := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card F = Fintype.card ((A ⊕ (D ⊕ U)) ⊕ E) := by
    rw [← Module.finrank_eq_card_basis b,Module.finrank_fintype_fun_eq_card]
  let f : F ≃ ((A ⊕ (D ⊕ U)) ⊕ E) := Fintype.equivOfCardEq hc
  let e : F ≃ A ⊕ (D ⊕ U) ⊕ E := f.trans (Equiv.sumAssoc A (D ⊕ U) E)
  let RO : Matrix F U K := fun i j => (bO (Sum.inr j) : F → K) i
  let RR : Matrix F E K := fun i j => b (Sum.inr j) i
  refine ⟨U,E,RO,RR,e,?_,fun j => (bO (Sum.inr j)).2⟩
  let b' := b.reindex f.symm
  have hM : ((cotypeFullOutSource1444 W₀ W₁ d RO RR).submatrix id e) =
      (show Matrix F F K from fun i j => b' j i) := by
    ext i j
    have h' (k : (A ⊕ (D ⊕ U)) ⊕ E) :
        cotypeFullOutSource1444 W₀ W₁ d RO RR i ((Equiv.sumAssoc A (D ⊕ U) E) k)
        = b k i := by
      rcases k with ((k|(k|k))|k)
      · exact (congrFun (hA k) i).symm
      · have he := congrFun (hB (Sum.inl k)) i
        rw [hD k] at he
        exact he.symm
      · exact (congrFun (hB (Sum.inr k)) i).symm
      · rfl
    simpa only [Matrix.submatrix_apply,id_eq,e,b',Basis.reindex_apply,Equiv.symm_symm,Equiv.trans_apply] using h' (f j)
  rw [hM]
  exact cotype_matrix_of_basis_det1521 b'

#print axioms x2_cotype_actual_source_completion1521
end RectangularH3.X2
