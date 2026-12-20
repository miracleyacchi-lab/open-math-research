import SharedSpineFullMultibatchGlues
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
variable {K I G T Y D A : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype G] [DecidableEq G]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D] [AddCommGroup A] [Module K A]

noncomputable def multibatchPreRaw (rows : I → Y →ₗ[K] ((Y × D) × (G → A))) :
    ((I → K) ⊗[K] Y) →ₗ[K] ((Y × D) × (G → A)) :=
  TensorProduct.lift (Fintype.linearCombination K rows)

noncomputable def multibatchGlueRawRadial (i₀ i₁ : I) (ig : G → I)
    (lam : G → K) (y : G → A →ₗ[K] Y) (b : Basis T K A) (j : G × T) :
    (I → K) ⊗[K] Y :=
  (lam j.1 • Pi.single i₀ 1 + Pi.single i₁ 1 + Pi.single (ig j.1) 1)
    ⊗ₜ[K] y j.1 (b j.2)

theorem multibatchGlueRawRadial_image
    (rows : I → Y →ₗ[K] ((Y × D) × (G → A)))
    (i₀ i₁ : I) (ig : G → I) (lam : G → K)
    (A₁ : Y →ₗ[K] Y) (Ag : G → Y →ₗ[K] Y)
    (P₁ : Y →ₗ[K] D) (Pg : G → Y →ₗ[K] A)
    (h₀ : ∀ z, rows i₀ z = ((z,0),0))
    (h₁ : ∀ z, rows i₁ z = ((A₁ z,P₁ z),0))
    (hg : ∀ g z, rows (ig g) z = ((Ag g z,0),Pi.single g (Pg g z)))
    (y : G → A →ₗ[K] Y) (Z : G → A →ₗ[K] Y) (J : G → A →ₗ[K] D)
    (hZ : ∀ g, Z g = (lam g • LinearMap.id + A₁ + Ag g).comp (y g))
    (hP₁ : ∀ g, P₁.comp (y g) = J g)
    (hPg : ∀ g, (Pg g).comp (y g) = LinearMap.id)
    (b : Basis T K A) (j : G × T) :
    multibatchPreRaw rows (multibatchGlueRawRadial i₀ i₁ ig lam y b j) =
      fullMultibatchGraph (fun g => (Z g).prod (J g)) (Pi.single j.1 (b j.2)) := by
  classical
  have h1 := LinearMap.congr_fun (hP₁ j.1) (b j.2)
  have h2 := LinearMap.congr_fun (hPg j.1) (b j.2)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  let C : G → A →ₗ[K] Y × D := fun g => (Z g).prod (J g)
  let v : G → A := Pi.single j.1 (b j.2)
  have hgraph : fullMultibatchGraph C v = (C j.1 (b j.2), v) := by
    change ((∑ g, (C g).comp (proj g)) v, v) = _
    congr 1
    simp only [LinearMap.sum_apply, comp_apply, proj_apply, v]
    rw [Finset.sum_eq_single j.1 (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (fun hi => (hi (Finset.mem_univ j.1)).elim)]
    simp
  change _ = fullMultibatchGraph C v
  rw [hgraph]
  simp [multibatchPreRaw, multibatchGlueRawRadial, Fintype.linearCombination_apply_single,
    h₀, h₁, hg, h1,h2,C,hZ,v]

theorem multibatchGlued_actual_kernel
    [Fintype T] (rows : I → Y →ₗ[K] ((Y × D) × (G → A)))
    (i₀ i₁ : I) (ig : G → I) (lam : G → K)
    (A₁ : Y →ₗ[K] Y) (Ag : G → Y →ₗ[K] Y)
    (P₁ : Y →ₗ[K] D) (Pg : G → Y →ₗ[K] A)
    (h₀ : ∀ z, rows i₀ z = ((z,0),0))
    (h₁ : ∀ z, rows i₁ z = ((A₁ z,P₁ z),0))
    (hg : ∀ g z, rows (ig g) z = ((Ag g z,0),Pi.single g (Pg g z)))
    (y : G → A →ₗ[K] Y) (Z : G → A →ₗ[K] Y) (J : G → A →ₗ[K] D)
    (hZ : ∀ g, Z g = (lam g • LinearMap.id + A₁ + Ag g).comp (y g))
    (hP₁ : ∀ g, P₁.comp (y g) = J g)
    (hPg : ∀ g, (Pg g).comp (y g) = LinearMap.id)
    (b : Basis T K A) :
    ker ((fullMultibatchGlue (fun g => (Z g).prod (J g))).comp (multibatchPreRaw rows)) =
      ker (multibatchPreRaw rows) ⊔ Submodule.span K
        (Set.range (multibatchGlueRawRadial i₀ i₁ ig lam y b)) := by
  classical
  let P := multibatchPreRaw rows
  let C : G → A →ₗ[K] Y × D := fun g => (Z g).prod (J g)
  let R := multibatchGlueRawRadial i₀ i₁ ig lam y b
  have him : ∀ j, P (R j) = fullMultibatchGraph C (Pi.single j.1 (b j.2)) :=
    multibatchGlueRawRadial_image rows i₀ i₁ ig lam A₁ Ag P₁ Pg h₀ h₁ hg y Z J hZ hP₁ hPg b
  have hspan : (Submodule.span K (Set.range R)).map P = ker (fullMultibatchGlue C) := by
    rw [fullMultibatchGlue_ker, Submodule.map_span, ← Set.range_comp]
    let B : Basis (Sigma fun _ : G => T) K (G → A) := Pi.basis (fun _ => b)
    have he : Set.range (P ∘ R) = Set.range (fullMultibatchGraph C ∘ B) := by
      ext v
      constructor
      · rintro ⟨⟨g,j⟩,rfl⟩
        exact ⟨⟨g,j⟩, by simpa [Function.comp_def,B,Pi.basis_apply] using (him (g,j)).symm⟩
      · rintro ⟨⟨g,j⟩,rfl⟩
        exact ⟨(g,j), by simpa [Function.comp_def,B,Pi.basis_apply] using him (g,j)⟩
    rw [he,Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top]
  change (ker (fullMultibatchGlue C)).comap P = _
  rw [← hspan, Submodule.comap_map_eq, sup_comm]
#print axioms multibatchGlued_actual_kernel
end RectangularH3.SharedSpine
