import SharedSpineFullMultibatchScalarNormalRange
import SharedSpineContactCancel
import Mathlib.LinearAlgebra.TensorProduct.Pi

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap TensorProduct
open scoped TensorProduct

noncomputable def rectangularPairTensorEquiv {a b : ℕ} :
    ((Fin a → ℂ) ⊗[ℂ] (Fin b → ℂ)) ≃ₗ[ℂ] Pair a b :=
  TensorProduct.comm ℂ (Fin a → ℂ) (Fin b → ℂ) ≪≫ₗ
    TensorProduct.piScalarRight ℂ ℂ (Fin b → ℂ) (Fin a)

theorem rectangularPairTensorEquiv_tmul {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ) :
    rectangularPairTensorEquiv (x ⊗ₜ[ℂ] y) = radial x y := by
  funext i j
  simp [rectangularPairTensorEquiv,TensorProduct.piScalarRightHom_tmul,radial]

/-- The actual physical scalar product roster and its distinguished
first/second marks become precisely the literal raw radial span and
literal full pair-derivative images. The same quotient map Φ realizes
both readbacks simultaneously. -/
theorem scalar_physical_product_roster_raw_readback
    {a b r : ℕ} {A B W J : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup W] [Module ℂ W]
    (e₁ : A ≃ₗ[ℂ] (Fin a → ℂ)) (e₂ : B ≃ₗ[ℂ] (Fin b → ℂ))
    (Φ₀ : A ⊗[ℂ] B →ₗ[ℂ] W) (hΦ₀ : Function.Surjective Φ₀)
    (x₀ : Fin r → A) (y₀ : Fin r → B)
    (hR : Submodule.span ℂ (Set.range (fun i => x₀ i ⊗ₜ[ℂ] y₀ i)) = LinearMap.ker Φ₀)
    (mark : J → Fin r) :
    let x := e₁ ∘ x₀
    let y := e₂ ∘ y₀
    ∃ Φ : Pair a b →ₗ[ℂ] W, Function.Surjective Φ ∧
      radialSpan x y = LinearMap.ker Φ ∧
      ∀ i : J, (LinearMap.range (pairDLinear (x (mark i)) (y (mark i)))).map Φ =
        Submodule.span ℂ (Set.range (fun uv : A × B =>
          Φ₀ (uv.1 ⊗ₜ[ℂ] y₀ (mark i) + x₀ (mark i) ⊗ₜ[ℂ] uv.2))) := by
  classical
  let x := e₁ ∘ x₀
  let y := e₂ ∘ y₀
  let e := (TensorProduct.congr e₁ e₂) ≪≫ₗ rectangularPairTensorEquiv
  let Φ := Φ₀.comp e.symm.toLinearMap
  have he (u : A) (v : B) : e (u ⊗ₜ[ℂ] v) = radial (e₁ u) (e₂ v) := by
    simp [e,rectangularPairTensorEquiv_tmul]
  have hrad : radialSpan x y =
      (Submodule.span ℂ (Set.range (fun i => x₀ i ⊗ₜ[ℂ] y₀ i))).map e.toLinearMap := by
    rw [Submodule.map_span,← Set.range_comp]
    congr 1
  refine ⟨Φ,hΦ₀.comp e.symm.surjective,?_,?_⟩
  · rw [hrad,hR]
    ext u
    constructor
    · rintro ⟨w,hw,rfl⟩
      apply LinearMap.mem_ker.mpr
      change Φ₀ (e.symm (e w)) = 0
      rw [e.symm_apply_apply,LinearMap.mem_ker.mp hw]
    · intro hu
      exact ⟨e.symm u,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hu),e.apply_symm_apply u⟩
  · intro i
    let T := LinearMap.range (pairDLinear (x (mark i)) (y (mark i)))
    let f : A × B → W := fun uv => Φ₀ (uv.1 ⊗ₜ[ℂ] y₀ (mark i) + x₀ (mark i) ⊗ₜ[ℂ] uv.2)
    have hpair (u : A) (v : B) :
        pairD (x (mark i)) (e₁ u) (y (mark i)) (e₂ v) =
          e (u ⊗ₜ[ℂ] y₀ (mark i) + x₀ (mark i) ⊗ₜ[ℂ] v) := by
      rw [map_add,he,he]
      rfl
    have hf (u : A) (v : B) :
        Φ (pairD (x (mark i)) (e₁ u) (y (mark i)) (e₂ v)) = f (u,v) := by
      rw [hpair]
      change Φ₀ (e.symm (e (u ⊗ₜ[ℂ] y₀ (mark i) + x₀ (mark i) ⊗ₜ[ℂ] v))) = _
      rw [e.symm_apply_apply]
    apply le_antisymm
    · rintro _ ⟨_,⟨⟨uu,vv⟩,rfl⟩,rfl⟩
      obtain ⟨u,rfl⟩ := e₁.surjective uu
      obtain ⟨v,rfl⟩ := e₂.surjective vv
      change Φ (pairD (x (mark i)) (e₁ u) (y (mark i)) (e₂ v)) ∈ Submodule.span ℂ (Set.range f)
      rw [hf]
      exact Submodule.subset_span ⟨(u,v),rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,v⟩,rfl⟩
      change f (u,v) ∈ T.map Φ
      rw [← hf]
      exact ⟨_,⟨(e₁ u,e₂ v),rfl⟩,rfl⟩

#print axioms scalar_physical_product_roster_raw_readback
end RectangularH3.SharedSpine.Literal
