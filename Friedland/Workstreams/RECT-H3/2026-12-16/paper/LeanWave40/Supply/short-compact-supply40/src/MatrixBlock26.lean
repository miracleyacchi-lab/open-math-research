import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RectangularH3.Split26
open scoped BigOperators
open Matrix

theorem reindex_surj {F U V W X : Type*} [CommSemiring F] [Fintype V] [Fintype X]
    (er : U ≃ W) (ec : V ≃ X) (m : Matrix U V F) (n : Matrix W X F)
    (hn : Function.Surjective n.mulVec)
    (eq : ∀ i j, m i j = n (er i) (ec j)) : Function.Surjective m.mulVec := by
  intro o
  obtain ⟨v,hv⟩ := hn (o ∘ er.symm)
  refine ⟨v ∘ ec, ?_⟩
  funext i
  change (∑ j : V, m i j * v (ec j)) = o i
  simp_rw [eq]
  rw [ec.sum_comp (fun j => n (er i) j * v j)]
  exact (congrFun hv (er i)).trans (by simp)

theorem glue_by_equiv {F U V W X R C : Type*} [CommSemiring F]
    [Fintype W] [Fintype X] [Fintype C]
    (er : U ⊕ V ≃ R) (ec : W ⊕ X ≃ C)
    (m1 : Matrix U W F) (m2 : Matrix V X F) (m : Matrix R C F)
    (h1 : Function.Surjective m1.mulVec) (h2 : Function.Surjective m2.mulVec)
    (e11 : ∀ i j, m (er (.inl i)) (ec (.inl j)) = m1 i j)
    (e12 : ∀ i j, m (er (.inl i)) (ec (.inr j)) = 0)
    (e21 : ∀ i j, m (er (.inr i)) (ec (.inl j)) = 0)
    (e22 : ∀ i j, m (er (.inr i)) (ec (.inr j)) = m2 i j) :
    Function.Surjective m.mulVec := by
  intro o
  obtain ⟨v1,hv1⟩ := h1 (fun i => o (er (.inl i)))
  obtain ⟨v2,hv2⟩ := h2 (fun i => o (er (.inr i)))
  let v : W ⊕ X → F := Sum.elim v1 v2
  refine ⟨v ∘ ec.symm, ?_⟩
  funext i
  obtain ⟨i,rfl⟩ := er.surjective i
  change (∑ j : C, m (er i) j * v (ec.symm j)) = o (er i)
  rw [← ec.sum_comp]
  rw [Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, v, Sum.elim_inl, Sum.elim_inr]
  cases i with
  | inl i =>
    simp only [e11,e12,zero_mul,Finset.sum_const_zero,add_zero]
    exact congrFun hv1 i
  | inr i =>
    simp only [e21,e22,zero_mul,Finset.sum_const_zero,zero_add]
    exact congrFun hv2 i

#print axioms reindex_surj
#print axioms glue_by_equiv
end RectangularH3.Split26
