import X2OwnerCofactorAction1328
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.X2
open Module Set

universe v

variable {K : Type*} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem sum_extend_preserves1419 {A : Type*} {u : A → V}
    (h : LinearIndependent K u) (i : A) :
    Basis.sumExtend h (Sum.inl i) = u i := by
  classical
  simp [Basis.sumExtend]
  rfl

/-- One extends the actual cleared star frame inside the physical Out
preimage, combines it with the same actual W frame, then takes an ambient
complement. All specified columns survive literally. -/
theorem x2_cotype_source_basis1419 {A D : Type*} (W Out : Submodule K V)
    (w : A → W) (u : D → Out)
    (hw : LinearIndependent K w) (hu : LinearIndependent K u)
    (hWO : Disjoint W Out) :
    ∃ (E F : Type v) (bOut : Basis (D ⊕ E) K Out) (b : Basis ((A ⊕ (D ⊕ E)) ⊕ F) K V),
      (∀ i, bOut (Sum.inl i) = u i) ∧
      (∀ i, b (Sum.inl (Sum.inl i)) = (w i : V)) ∧
      (∀ j, b (Sum.inl (Sum.inr j)) = (bOut j : V)) := by
  classical
  let bOut := Basis.sumExtend hu
  have hW : LinearIndependent K (fun i => (w i : V)) :=
    hw.map' W.subtype W.ker_subtype
  have hO : LinearIndependent K (fun i => (bOut i : V)) :=
    bOut.linearIndependent.map' Out.subtype Out.ker_subtype
  have hw' : Submodule.span K (Set.range (fun i => (w i : V))) ≤ W :=
    Submodule.span_le.mpr (fun _ ⟨i,hi⟩ => hi ▸ (w i).2)
  have ho' : Submodule.span K (Set.range (fun i => (bOut i : V))) ≤ Out :=
    Submodule.span_le.mpr (fun _ ⟨i,hi⟩ => hi ▸ (bOut i).2)
  have h : LinearIndependent K (Sum.elim (fun i => (w i : V)) (fun i => (bOut i : V))) :=
    hW.sum_type hO (hWO.mono hw' ho')
  exact ⟨_,_,bOut,Basis.sumExtend h,sum_extend_preserves1419 hu,
    fun i => sum_extend_preserves1419 h (Sum.inl i),
    fun j => sum_extend_preserves1419 h (Sum.inr j)⟩

#print axioms x2_cotype_source_basis1419
end RectangularH3.X2
