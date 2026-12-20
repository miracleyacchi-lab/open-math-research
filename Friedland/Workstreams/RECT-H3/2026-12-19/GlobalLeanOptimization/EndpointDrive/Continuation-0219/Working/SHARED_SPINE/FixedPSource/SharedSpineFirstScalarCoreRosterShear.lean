import SharedSpineFirstBatchPosition
import SharedSpinePhysicalScalarCore
namespace RectangularH3.SharedSpine
open LinearMap Module TensorProduct
variable {K Y D I J : Type} [Field K]
  [Fintype I] [DecidableEq I]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
theorem first_scalar_core_roster_shear
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D)
    (F : I → Y →ₗ[K] Y × D)
    (x : J → Option I → K) (y : J → Y)
    (hs : Function.Surjective (scalarTangentPreRaw (LinearMap.inl K Y D) F))
    (hi : LinearIndependent K (fun j => x j ⊗ₜ[K] y j))
    (hk : Submodule.span K (Set.range (fun j => x j ⊗ₜ[K] y j)) =
      (scalarTangentPreRaw (LinearMap.inl K Y D) F).ker) :
    let G := fun i => firstBatchChangedRow E C (F i)
    let z := fun j => (firstBatchCoreChange E).symm (y j)
    Function.Surjective (scalarTangentPreRaw (LinearMap.inl K Y D) G) ∧
    LinearIndependent K (fun j => x j ⊗ₜ[K] z j) ∧
    Submodule.span K (Set.range (fun j => x j ⊗ₜ[K] z j)) =
      (scalarTangentPreRaw (LinearMap.inl K Y D) G).ker := by
  classical
  dsimp only
  let e := TensorProduct.congr (LinearEquiv.refl K (Option I → K))
    (firstBatchCoreChange E).symm
  let P := scalarTangentPreRaw (LinearMap.inl K Y D) F
  let Q := scalarTangentPreRaw (LinearMap.inl K Y D) (fun i => firstBatchChangedRow E C (F i))
  let w := (firstBatchPrimalChange E C).symm
  have h : Q.comp e.toLinearMap = w.toLinearMap.comp P := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul u v =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change Q (e (u ⊗ₜ[K] v)) = w (P (u ⊗ₜ[K] v))
      rw [show e (u ⊗ₜ[K] v) = u ⊗ₜ[K] (firstBatchCoreChange E).symm v by simp [e]]
      simp only [Q,P,scalar_physical_row_sum,scalar_physical_rows_tmul,map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro i _
      cases i with
      | none =>
        have h₀ := LinearMap.congr_fun (firstBatchChangedRow_preserves_F0 E C)
          (u none • (firstBatchCoreChange E).symm v)
        simpa [w, firstBatchChangedRow] using h₀.symm
      | some i => simp [w,firstBatchChangedRow]
  have hw (z : (Option I → K) ⊗[K] Y) : Q (e z) = w (P z) := LinearMap.congr_fun h z
  have hker : P.ker.map e.toLinearMap = Q.ker := by
    ext z
    constructor
    · rintro ⟨z,hz,rfl⟩
      change P z = 0 at hz
      change Q (e z) = 0
      rw [hw,hz,map_zero]
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      change P (e.symm z) = 0
      change Q z = 0 at hz
      apply w.injective
      rw [← hw,e.apply_symm_apply,hz,map_zero]
  have ht (j : J) : e (x j ⊗ₜ[K] y j) =
      x j ⊗ₜ[K] (firstBatchCoreChange E).symm (y j) := by simp [e]
  have hfun : (fun j => x j ⊗ₜ[K] (firstBatchCoreChange E).symm (y j)) =
      e ∘ (fun j => x j ⊗ₜ[K] y j) := funext fun j => (ht j).symm
  rw [hfun]
  refine ⟨?_,?_,?_⟩
  · intro z
    obtain ⟨v,hv⟩ := hs (w.symm z)
    exact ⟨e v, by rw [hw, show P v = w.symm z from hv,w.apply_symm_apply]⟩
  · exact hi.map' e.toLinearMap e.ker
  · rw [← hker,← hk,Submodule.map_span,← Set.range_comp]
    rfl
#print axioms first_scalar_core_roster_shear
end RectangularH3.SharedSpine
