import EvenDivisorQFrame1716
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace RectangularH3.EvenDivisor
open Matrix Module
open scoped BigOperators Matrix
noncomputable section
/-- Complete the literal original third factors, retaining their order
as the first columns, not just a basis of the same span. -/
theorem original_third_frame1716 {m l c : ℕ}
    (κ : (Fin m ⊕ Fin l) ≃ Fin c)
    (v : Fin m → Fin c → ℂ) (hi : LinearIndependent ℂ v) :
    ∃ Z : Fin c → Fin c → ℂ,
      (∀ i, Z (κ (.inl i)) = v i) ∧
      Function.Surjective (Matrix.of (fun j f => Z f j)).mulVec := by
  classical
  let B := Basis.sumExtend hi
  let : Finite (Fin m ⊕ Basis.sumExtendIndex hi) := Module.Finite.finite_basis B
  let : Finite (Basis.sumExtendIndex hi) := Finite.of_injective (@Sum.inr (Fin m) (Basis.sumExtendIndex hi)) Sum.inr_injective
  let : Fintype (Basis.sumExtendIndex hi) := Fintype.ofFinite _
  have hc : Fintype.card (Basis.sumExtendIndex hi)=l := by
    have h := Module.finrank_eq_card_basis B
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin] at h
    have hh := Fintype.card_congr κ
    simp only [Fintype.card_sum,Fintype.card_fin] at hh
    omega
  let e := Equiv.sumCongr (Equiv.refl (Fin m)) (Fintype.equivFinOfCardEq hc).symm
  let E : Fin c ≃ (Fin m ⊕ Basis.sumExtendIndex hi) := κ.symm.trans e
  let Z : Fin c → Fin c → ℂ := fun f => B (E f)
  refine ⟨Z,?_,?_⟩
  · intro i
    change B (e (κ.symm (κ (.inl i))))=v i
    rw [Equiv.symm_apply_apply]
    change B (.inl i)=v i
    simp only [B,Basis.sumExtend,Basis.reindex_apply,Basis.coe_extend]
    change ((Equiv.Set.sumDiffSubset (hi.linearIndepOn_id.subset_extend (Set.subset_univ _))
      (.inl ((Equiv.ofInjective v hi.injective) i))) : (Fin c → ℂ)) = v i
    rw [Equiv.Set.sumDiffSubset_apply_inl]
    rfl
  · intro x
    let b := B.reindex E.symm
    refine ⟨fun j=>b.repr x j,?_⟩
    have hx : (∑ j, b.repr x j • b j)=x := b.sum_repr x
    funext h
    have hh := congrFun hx h
    simpa [Matrix.mulVec,dotProduct,Pi.smul_apply,Z,b,mul_comm] using hh
end
end RectangularH3.EvenDivisor
