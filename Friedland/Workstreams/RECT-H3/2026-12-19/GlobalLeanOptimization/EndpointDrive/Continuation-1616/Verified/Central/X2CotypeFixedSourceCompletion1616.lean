import X2CotypeSourceBasis1419
import X2CotypeFullOutSource1444
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace RectangularH3.X2
open Matrix Module

universe v
variable {K F A D : Type v} [Field K]
  [Fintype F] [DecidableEq F] [Fintype A] [Fintype D]

private theorem cotype_matrix_of_basis_det1616 (b : Basis F K (F → K)) :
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
theorem x2_cotype_fixed_source_completion1616
    (W₀ : Matrix F A K) (W₁ : Matrix A D K) (d : F → K)
    (W O : Submodule K (F → K))
    (hW : ∀ i,(W₀.col i) ∈ W)
    (hO : ∀ i,((diagonal d * (W₀*W₁)).col i) ∈ O)
    (hw : LinearIndependent K W₀.col)
    (hu : LinearIndependent K (diagonal d * (W₀*W₁)).col)
    (hDis : Disjoint W O)
    {U₀ E₀ : Type v} [Fintype U₀] [Fintype E₀]
    (e : F ≃ A ⊕ (D ⊕ U₀) ⊕ E₀)
    (hOut : Fintype.card D + Fintype.card U₀ = finrank K O) :
    ∃ (RO : Matrix F U₀ K) (RR : Matrix F E₀ K),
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
  let : Fintype U := by
    letI : Fintype (D ⊕ U) := FiniteDimensional.fintypeBasisIndex bO
    exact Fintype.ofInjective (Sum.inr : U → D ⊕ U) Sum.inr_injective
  let : Fintype E := by
    letI : Fintype ((A ⊕ (D ⊕ U)) ⊕ E) := FiniteDimensional.fintypeBasisIndex b
    exact Fintype.ofInjective (Sum.inr : E → (A ⊕ (D ⊕ U)) ⊕ E) Sum.inr_injective
  have huCard : Fintype.card U₀ = Fintype.card U := by
    have hbO := Module.finrank_eq_card_basis bO
    rw [Fintype.card_sum] at hbO
    omega
  have heCard : Fintype.card E₀ = Fintype.card E := by
    have hb := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at hb
    have he := Fintype.card_congr e
    simp only [Fintype.card_sum] at hb he
    omega
  let eu := Fintype.equivOfCardEq huCard
  let ee := Fintype.equivOfCardEq heCard
  let f := (Equiv.sumAssoc A (D ⊕ U₀) E₀).symm.trans
    (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl A) (Equiv.sumCongr (Equiv.refl D) eu)) ee)
  let RO : Matrix F U₀ K := fun i j => (bO (Sum.inr (eu j)) : F → K) i
  let RR : Matrix F E₀ K := fun i j => b (Sum.inr (ee j)) i
  refine ⟨RO,RR,?_,fun j => (bO (Sum.inr (eu j))).2⟩
  let b' := b.reindex (e.trans f).symm
  have hM : ((cotypeFullOutSource1444 W₀ W₁ d RO RR).submatrix id e) =
      (show Matrix F F K from fun i j => b' j i) := by
    ext i j
    have h' (k : A ⊕ (D ⊕ U₀) ⊕ E₀) :
        cotypeFullOutSource1444 W₀ W₁ d RO RR i k = b (f k) i := by
      rcases k with (k|((k|k)|k))
      · exact (congrFun (hA k) i).symm
      · have hh := congrFun (hB (Sum.inl k)) i
        rw [hD k] at hh
        exact hh.symm
      · exact (congrFun (hB (Sum.inr (eu k))) i).symm
      · rfl
    simpa only [Matrix.submatrix_apply,id_eq,b',Basis.reindex_apply,Equiv.symm_symm,Equiv.trans_apply] using h' (e j)
  rw [hM]
  exact cotype_matrix_of_basis_det1616 b'

#print axioms x2_cotype_fixed_source_completion1616
end RectangularH3.X2
