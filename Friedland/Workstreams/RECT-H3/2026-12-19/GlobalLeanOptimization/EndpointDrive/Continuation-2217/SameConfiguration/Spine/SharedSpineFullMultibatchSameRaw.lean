import SharedSpineFullMultibatchRawKernel
import SharedSpineFullMultibatchPrescribed

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
variable {K I G T Y D A : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype G] [DecidableEq G] [Fintype T]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D] [AddCommGroup A] [Module K A]

/-- A single family of solved graphs on the original raw row array supplies
both the actual radical kernel after gluing and the prescribed dual pencils. -/
theorem fullMultibatch_same_raw_kernel_and_pencils
    (rows : I → Y →ₗ[K] ((Y × D) × (G → A)))
    (i₀ i₁ : I) (ig : G → I) (μ : G → K)
    (A₁ : Y →ₗ[K] Y) (Ag : G → Y →ₗ[K] Y)
    (P₁ : Y →ₗ[K] D) (Pg : G → Y →ₗ[K] A)
    (h₀ : ∀ z, rows i₀ z = ((z,0),0))
    (h₁ : ∀ z, rows i₁ z = ((A₁ z,P₁ z),0))
    (hg : ∀ g z, rows (ig g) z = ((Ag g z,0),Pi.single g (Pg g z)))
    (b : Basis T K A) (J : G → A →ₗ[K] D)
    {L : G → Type} (lam : (g : G) → L g → K)
    (r : (g : G) → L g → Dual K Y)
    (old : (g : G) → L g → Dual K A) (target : (g : G) → L g → Dual K D)
    (hs : ∀ g, Function.Surjective
      (((LinearMap.pi (r g)).comp (μ g • LinearMap.id + A₁ + Ag g)).prod (P₁.prod (Pg g)))) :
    ∃ (y : G → A →ₗ[K] Y) (Z : G → A →ₗ[K] Y),
      (∀ g, Function.Injective (y g)) ∧
      ker ((fullMultibatchGlue (fun g => (Z g).prod (J g))).comp (multibatchPreRaw rows)) =
        ker (multibatchPreRaw rows) ⊔ Submodule.span K
          (Set.range (multibatchGlueRawRadial i₀ i₁ ig μ y b)) ∧
      ∀ g i,
        (∀ v, ((r g i).coprod (target g i))
          (fullMultibatchGlue (fun h => (Z h).prod (J h))
            ((Ag g v - lam g i • v,0),Pi.single g (Pg g v))) = 0) ↔
        (∀ v, ((r g i).coprod (old g i)) (Ag g v - lam g i • v,Pg g v) = 0) := by
  classical
  choose y Z hy hZ hr hP₁ hPg using fun g =>
    fullMultibatch_actual_graph_section (μ g) A₁ (Ag g) P₁ (Pg g)
      (LinearMap.pi (r g))
      (LinearMap.pi (fun i => -(old g i) - (target g i).comp (J g))) (J g) (hs g)
  refine ⟨y,Z,hy,?_,?_⟩
  · exact multibatchGlued_actual_kernel rows i₀ i₁ ig μ A₁ Ag P₁ Pg h₀ h₁ hg
      y Z J hZ hP₁ hPg b
  · intro g i
    exact fullMultibatch_other_glued_prescribed Z J g (Ag g) (Pg g) (lam g)
      (r g) (old g) (target g) (hr g) i
#print axioms fullMultibatch_same_raw_kernel_and_pencils
end RectangularH3.SharedSpine
