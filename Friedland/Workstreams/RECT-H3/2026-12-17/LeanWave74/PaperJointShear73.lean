import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
namespace RectangularH3.Paper
section
variable {K U S D : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  [AddCommGroup D] [Module K D]

def jointShear73 (J : U →ₗ[K] S) : (U × S) ≃ₗ[K] (U × S) where
  toFun z := (z.1,z.2-J z.1)
  invFun z := (z.1,z.2+J z.1)
  left_inv := by rintro ⟨u,s⟩; change (u,s-J u+J u)=(u,s); rw [sub_add_cancel]
  right_inv := by rintro ⟨u,s⟩; change (u,s+J u-J u)=(u,s); rw [add_sub_cancel_right]
  map_add' := by
    rintro ⟨u,s⟩ ⟨v,t⟩
    apply Prod.ext
    · rfl
    · change s+t-J (u+v)=(s-J u)+(t-J v)
      rw [map_add]
      abel
  map_smul' := by
    rintro a ⟨u,s⟩
    apply Prod.ext
    · rfl
    · change a • s-J (a • u)=a • (s-J u)
      rw [map_smul,smul_sub]

theorem jointShear_normalize73 (J : U →ₗ[K] S) (ψ : S →ₗ[K] D)
    (ζ : U →ₗ[K] D) (h : ψ.comp J=ζ) (z : U × S) :
    ζ (jointShear73 J z).1+ψ (jointShear73 J z).2=ψ z.2 := by
  change ζ z.1+ψ (z.2-J z.1)=ψ z.2
  have he : ψ (J z.1)=ζ z.1 := LinearMap.congr_fun h z.1
  rw [map_sub,he]
  abel

theorem jointShear_fix_scalar73 (J : U →ₗ[K] S) (s : S) :
    jointShear73 J (0,s)=(0,s) := by
  change ((0 : U),s-J 0)=(0,s)
  rw [map_zero,sub_zero]

theorem jointShear_tangent73 (J : U →ₗ[K] S) (U₀ : Submodule K U) (H : Submodule K S)
    (hJ : ∀ u ∈ U₀, J u ∈ H) (z : U × S) :
    jointShear73 J z ∈ U₀.prod H ↔ z ∈ U₀.prod H := by
  change (z.1 ∈ U₀ ∧ z.2-J z.1 ∈ H) ↔ (z.1 ∈ U₀ ∧ z.2 ∈ H)
  constructor
  · rintro ⟨hu,hs⟩
    exact ⟨hu,by simpa only [sub_add_cancel] using H.add_mem hs (hJ _ hu)⟩
  · rintro ⟨hu,hs⟩
    exact ⟨hu,H.sub_mem hs (hJ _ hu)⟩
theorem jointShear_image73 {W : Type*} [AddCommGroup W] [Module K W]
    (J : U →ₗ[K] S) (Q : (U × S) →ₗ[K] W) (U₀ : Submodule K U) (H : Submodule K S)
    (hJ : ∀ u ∈ U₀, J u ∈ H) :
    (U₀.prod H).map (Q.comp (jointShear73 J).toLinearMap) = (U₀.prod H).map Q := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨jointShear73 J z,(jointShear_tangent73 J U₀ H hJ z).2 hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let v := (jointShear73 J).symm z
    have he : jointShear73 J v=z := (jointShear73 J).apply_symm_apply z
    refine ⟨v, (jointShear_tangent73 J U₀ H hJ v).1 (he.symm ▸ hz), ?_⟩
    exact congrArg Q he

end
#print axioms jointShear_normalize73
#print axioms jointShear_fix_scalar73
#print axioms jointShear_tangent73
#print axioms jointShear_image73
end RectangularH3.Paper
