import SharedSpineFullMultibatchSameRaw
import SharedSpineFullMultibatchLeading

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
variable {K I G T Y D A : Type} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
  [Fintype G] [DecidableEq G] [Fintype T]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D] [AddCommGroup A] [Module K A]

/-- A single family of solved graphs on the original raw row array supplies
both the actual radical kernel after gluing and the prescribed dual pencils. -/
theorem fullMultibatch_select_same_raw_kernel_and_pencils
    (rows : I → Y →ₗ[K] ((Y × D) × (G → A)))
    (i₀ i₁ : I) (ig : G → I) (poles : G → Set K) (hpo : ∀ g, (poles g).Finite)
    (A₁ : Y →ₗ[K] Y) (Ag : G → Y →ₗ[K] Y)
    (P₁ : Y →ₗ[K] D) (Pg : G → Y →ₗ[K] A)
    (h₀ : ∀ z, rows i₀ z = ((z,0),0))
    (h₁ : ∀ z, rows i₁ z = ((A₁ z,P₁ z),0))
    (hg : ∀ g z, rows (ig g) z = ((Ag g z,0),Pi.single g (Pg g z)))
    (b : Basis T K A) (J : G → A →ₗ[K] D)
    {L : G → Type} [∀ g, Fintype (L g)] (lam : (g : G) → L g → K)
    (r : (g : G) → L g → Dual K Y)
    (old : (g : G) → L g → Dual K A) (target : (g : G) → L g → Dual K D)
    (hBase : ∀ g, Function.Surjective (((LinearMap.pi (r g))).prod (P₁.prod (Pg g)))) :
    ∃ (μ : G → K) (y : G → A →ₗ[K] Y) (Z : G → A →ₗ[K] Y),
      (∀ g, μ g ∉ poles g) ∧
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
  have hSel (g : G) : ∃ t : K, t ∉ poles g ∧ Function.Surjective
      (((LinearMap.pi (r g)).comp (t • LinearMap.id + A₁ + Ag g)).prod (P₁.prod (Pg g))) := by
    let S := LinearMap.pi (r g)
    obtain ⟨t,ht,hs⟩ := fullMultibatch_leading_three_rows S (S.comp (A₁ + Ag g))
      P₁ (Pg g) (poles g) (hpo g) (hBase g)
    refine ⟨t,ht,?_⟩
    change Function.Surjective ((S.comp (t • LinearMap.id + A₁ + Ag g)).prod (P₁.prod (Pg g)))
    have he : S.comp (t • LinearMap.id + A₁ + Ag g) = t • S + S.comp (A₁ + Ag g) := by
      apply LinearMap.ext
      intro z
      simp [add_assoc]
    rw [he]
    exact hs
  choose μ hμ hs using hSel
  obtain ⟨y,Z,hy,hker,hp⟩ := fullMultibatch_same_raw_kernel_and_pencils rows
    i₀ i₁ ig μ A₁ Ag P₁ Pg h₀ h₁ hg b J lam r old target hs
  exact ⟨μ,y,Z,hμ,hy,hker,hp⟩
#print axioms fullMultibatch_select_same_raw_kernel_and_pencils
end RectangularH3.SharedSpine
