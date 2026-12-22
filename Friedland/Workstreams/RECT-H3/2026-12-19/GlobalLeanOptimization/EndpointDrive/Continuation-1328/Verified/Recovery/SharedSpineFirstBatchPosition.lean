import SharedSpineFirstBatchVandermonde
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
namespace RectangularH3.SharedSpine
open Module

theorem first_batch_covector_position
    {K I V D : Type} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D]
    (r s : I → V) (a b : I → D)
    (hr : LinearIndependent K r) (hs : LinearIndependent K s) :
    ∃ (E : V ≃ₗ[K] V) (C : V →ₗ[K] D),
      ∀ i, E (r i) = s i ∧ a i + C (r i) = b i := by
  classical
  let X := Submodule.span K (Set.range r)
  let Y := Submodule.span K (Set.range s)
  let B₁ : Basis I K X := Basis.span hr
  let B₂ : Basis I K Y := Basis.span hs
  obtain ⟨X',hX⟩ := X.exists_isCompl
  obtain ⟨Y',hY⟩ := Y.exists_isCompl
  have hd : finrank K X' = finrank K Y' := by
    have hx := Submodule.finrank_add_eq_of_isCompl hX
    have hy := Submodule.finrank_add_eq_of_isCompl hY
    have he := (B₁.equiv B₂ (Equiv.refl I)).finrank_eq
    omega
  let EX := X.prodEquivOfIsCompl X' hX
  let EY := Y.prodEquivOfIsCompl Y' hY
  let G := B₁.equiv B₂ (Equiv.refl I)
  let E := EX.symm.trans ((G.prodCongr (LinearEquiv.ofFinrankEq X' Y' hd)).trans EY)
  let C := (B₁.constr K (fun i => b i - a i)).comp
    ((LinearMap.fst K X X').comp EX.symm.toLinearMap)
  refine ⟨E,C,?_⟩
  intro i
  have hx : (B₁ i).val = r i := Basis.coe_span_apply hr i
  have hy : (B₂ i).val = s i := Basis.coe_span_apply hs i
  have hh : EX.symm (r i) = (B₁ i,0) := by
    rw [← hx]
    exact Submodule.prodEquivOfIsCompl_symm_apply_left X X' hX (B₁ i)
  constructor
  · change EY (G ((EX.symm (r i)).1), (LinearEquiv.ofFinrankEq X' Y' hd) ((EX.symm (r i)).2)) = s i
    rw [hh]
    simp [EY,G,hy]
  · change a i + (B₁.constr K (fun i => b i - a i)) ((EX.symm (r i)).1) = b i
    rw [hh]
    simp

noncomputable def first_batch_covector_shear
    {K V D : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (E : V ≃ₗ[K] V) (C : V →ₗ[K] D) : (V × D) ≃ₗ[K] (V × D) where
  toFun x := (E x.1,x.2 + C x.1)
  invFun x := (E.symm x.1,x.2 - C (E.symm x.1))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp; abel
  map_smul' c x := by simp [smul_add]

theorem first_batch_graph_frames_realized
    {K I V D : Type} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D]
    (r s : I → V) (a b : I → D)
    (hr : LinearIndependent K r) (hs : LinearIndependent K s) :
    ∃ (E : V ≃ₗ[K] V) (C : V →ₗ[K] D),
      ∀ i, first_batch_covector_shear E C (r i,a i) = (s i,b i) := by
  obtain ⟨E,C,h⟩ := first_batch_covector_position r s a b hr hs
  exact ⟨E,C,fun i => Prod.ext (h i).1 (h i).2⟩
#print axioms first_batch_graph_frames_realized
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix Module Function
def firstBatchTailCovector {K D : Type} [Field K] [DecidableEq D] {t : ℕ}
    (h : D → ℕ) (lam : Fin t → K) (p : D × Fin t) (d : D) : K :=
  if p.1=d then lam p.2 ^ h d else 0

theorem first_batch_vandermonde_frames_to_prescribed
    {K D : Type} [Field K] [Fintype D] [DecidableEq D] {t : ℕ}
    (h : D → ℕ) (lam : Fin t → K) (hlam : Injective lam) (ht : ∀ g, t ≤ h g)
    (r : D × Fin t → (Sigma fun g => Fin (h g)) → K)
    (a : D × Fin t → D → K) (hr : LinearIndependent K r) :
    ∃ (E : ((Sigma fun g => Fin (h g)) → K) ≃ₗ[K] ((Sigma fun g => Fin (h g)) → K))
      (C : ((Sigma fun g => Fin (h g)) → K) →ₗ[K] (D → K)),
      ∀ i, first_batch_covector_shear E C
        (firstBatchRestrictedCovector h lam i, firstBatchTailCovector h lam i) = (r i,a i) :=
  first_batch_graph_frames_realized _ _ _ _
    (firstBatchRestrictedCovectors_independent h lam hlam ht) hr
#print axioms first_batch_vandermonde_frames_to_prescribed
end RectangularH3.SharedSpine
namespace RectangularH3.SharedSpine
open Module LinearMap

noncomputable def firstBatchPrimalChange
    {K Y D : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D) :
    (Y × D) ≃ₗ[K] (Y × D) := by
  let U : Y ≃ₗ[K] Y := (evalEquiv K Y).trans (E.dualMap.trans (evalEquiv K Y).symm)
  let T : D →ₗ[K] Y := (evalEquiv K Y).symm.toLinearMap.comp
    (C.dualMap.comp (evalEquiv K D).toLinearMap)
  exact
    { toFun := fun p => (U p.1 + T p.2,p.2)
      invFun := fun p => (U.symm (p.1 - T p.2),p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intro x y; simp; abel
      map_smul' := by intro c x; simp [smul_add] }

noncomputable def firstBatchCoreChange
    {K Y : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (E : Dual K Y ≃ₗ[K] Dual K Y) : Y ≃ₗ[K] Y :=
  (evalEquiv K Y).trans (E.dualMap.trans (evalEquiv K Y).symm)

theorem firstBatchPrimalChange_dual
    {K Y D : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D)
    (r : Dual K Y) (a : Dual K D) :
    (r.coprod a).comp (firstBatchPrimalChange E C).toLinearMap = (E r).coprod (a+C r) := by
  apply LinearMap.ext
  rintro ⟨y,d⟩
  simp [firstBatchPrimalChange, LinearMap.coprod_apply, add_left_comm,add_comm]

noncomputable def firstBatchChangedRow
    {K Y D : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D)
    (F : Y →ₗ[K] Y × D) : Y →ₗ[K] Y × D :=
  (firstBatchPrimalChange E C).symm.toLinearMap.comp
    (F.comp (firstBatchCoreChange E).toLinearMap)

theorem firstBatchChangedRow_preserves_F0
    {K Y D : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D) :
    firstBatchChangedRow E C (LinearMap.inl K Y D) = LinearMap.inl K Y D := by
  apply LinearMap.ext
  intro y
  apply (firstBatchPrimalChange E C).injective
  change (firstBatchPrimalChange E C) ((firstBatchPrimalChange E C).symm
      (LinearMap.inl K Y D (firstBatchCoreChange E y))) =
    (firstBatchPrimalChange E C) (LinearMap.inl K Y D y)
  rw [LinearEquiv.apply_symm_apply]
  change (firstBatchCoreChange E y, (0 : D)) =
    (firstBatchCoreChange E y + ((evalEquiv K Y).symm.toLinearMap.comp
      (C.dualMap.comp (evalEquiv K D).toLinearMap)) 0,0)
  rw [map_zero,add_zero]

theorem firstBatchChangedRow_pencil
    {K Y D : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D)
    (F : Y →ₗ[K] Y × D) (lam : K) (r : Dual K Y) (a : Dual K D) :
    (∀ y, ((E r).coprod (a+C r)) ((firstBatchChangedRow E C F) y -
      lam • (LinearMap.inl K Y D) y) = 0) ↔
      (∀ y, (r.coprod a) (F y - lam • ((LinearMap.inl K Y D) y)) = 0) := by
  have hF (y : Y) : (firstBatchPrimalChange E C)
      (firstBatchChangedRow E C F y - lam • (LinearMap.inl K Y D) y) =
      F (firstBatchCoreChange E y) - lam • (LinearMap.inl K Y D) (firstBatchCoreChange E y) := by
    have h₀ : (firstBatchPrimalChange E C) ((LinearMap.inl K Y D) y) =
      (LinearMap.inl K Y D) (firstBatchCoreChange E y) := by
      simp [firstBatchPrimalChange,firstBatchCoreChange]
    rw [map_sub,map_smul,h₀]
    change (firstBatchPrimalChange E C) ((firstBatchPrimalChange E C).symm
      (F (firstBatchCoreChange E y))) - _ = _
    rw [LinearEquiv.apply_symm_apply]
  rw [← firstBatchPrimalChange_dual]
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := (firstBatchCoreChange E).surjective y
    have hx := h x
    change (r.coprod a) ((firstBatchPrimalChange E C)
      (firstBatchChangedRow E C F x - lam • (LinearMap.inl K Y D) x)) = 0 at hx
    rwa [hF] at hx
  · intro h y
    change (r.coprod a) ((firstBatchPrimalChange E C)
      (firstBatchChangedRow E C F y - lam • (LinearMap.inl K Y D) y)) = 0
    rw [hF]
    exact h _
#print axioms firstBatchChangedRow_pencil
end RectangularH3.SharedSpine
