import SharedSpineEigenRadialIncrement
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.SharedSpine
open Module LinearMap
open scoped BigOperators

variable {V Y D G I : Type*} [Fintype G] [DecidableEq G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup D] [Module ℂ D]

noncomputable def sharedLaterTarget (A : G → Y →ₗ[ℂ] Y) (P : Y →ₗ[ℂ] D) :
    (G → Y) →ₗ[ℂ] Y × D :=
  ∑ g, ((A g).prod P).comp (proj g)

/-- Fix the original first two row maps and their single shared P.
The exact old kernel and ALL genuine later eigenslot radials span the
entire core kernel in the same physical row chart. -/
theorem shared_all_later_eigen_radials
    (old : V →ₗ[ℂ] Y × D) (e₀ e₁ : Y →ₗ[ℂ] V)
    (A₁ : Y →ₗ[ℂ] Y) (A : G → Y →ₗ[ℂ] Y) (P : Y →ₗ[ℂ] D)
    (h₀ : ∀ y, old (e₀ y) = (y,0))
    (h₁ : ∀ y, old (e₁ y) = (A₁ y,P y))
    [Fintype I] (b : G → Basis I ℂ Y) (μ : G → I → ℂ)
    (hb : ∀ g i, (A g-A₁) (b g i) = μ g i • b g i) :
    let R := fun n : G × I =>
      (-e₁ (b n.1 n.2) - μ n.1 n.2 • e₀ (b n.1 n.2),
        (Pi.single n.1 (b n.1 n.2) : G → Y))
    LinearMap.ker (old.coprod (sharedLaterTarget A P)) =
      (LinearMap.ker old).map (LinearMap.inl ℂ V (G → Y)) ⊔
      Submodule.span ℂ (Set.range R) := by
  classical
  dsimp only
  let U : (G → Y) →ₗ[ℂ] Y × D := sharedLaterTarget A P
  let f₁ (g : G) : Y →ₗ[ℂ] V := e₁ + e₀.comp (A g-A₁)
  let f : (G → Y) →ₗ[ℂ] V := ∑ g, (f₁ g).comp (proj g)
  let u : (G → Y) →ₗ[ℂ] V × (G → Y) := (-f).prod LinearMap.id
  let R := fun n : G × I =>
    (-e₁ (b n.1 n.2) - μ n.1 n.2 • e₀ (b n.1 n.2),
      (Pi.single n.1 (b n.1 n.2) : G → Y))
  change LinearMap.ker (old.coprod U) =
    (LinearMap.ker old).map (LinearMap.inl ℂ V (G→Y)) ⊔ Submodule.span ℂ (Set.range R)
  have hf₁ (g : G) (y : Y) : old (f₁ g y) = (A g y,P y) := by
    simp only [f₁,LinearMap.add_apply,LinearMap.comp_apply,map_add,h₁,h₀,
      Prod.mk_add_mk,LinearMap.sub_apply,add_zero]
    congr 1
    abel
  have hf (y : G → Y) : old (f y) = U y := by
    simp only [f,U,sharedLaterTarget,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,map_sum,hf₁,LinearMap.prod_apply]
    rfl
  have hread (g : G) (i : I) : u (Pi.single g (b g i)) = R (g,i) := by
    have hh : f (Pi.single g (b g i)) = f₁ g (b g i) := by
      simp only [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
      rw [Finset.sum_eq_single g]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj,map_zero]
      · simp
    change (-f (Pi.single g (b g i)),Pi.single g (b g i)) = R (g,i)
    rw [hh]
    simp only [f₁,LinearMap.add_apply,LinearMap.comp_apply,hb,R,map_smul]
    abel
  have hu : LinearMap.range u = Submodule.span ℂ (Set.range R) := by
    let B : Basis (Σ g : G, I) ℂ (G → Y) := Pi.basis b
    have hr : Set.range (u ∘ B) = Set.range R := by
      ext x
      constructor
      · rintro ⟨⟨g,i⟩,rfl⟩
        exact ⟨(g,i),by simpa only [Function.comp_apply,B,Pi.basis_apply] using (hread g i).symm⟩
      · rintro ⟨⟨g,i⟩,rfl⟩
        exact ⟨⟨g,i⟩,by simpa only [Function.comp_apply,B,Pi.basis_apply] using hread g i⟩
    rw [← hr,Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top]
  rw [←hu]
  ext p
  rcases p with ⟨w,y⟩
  constructor
  · intro hm
    have hw : old w + U y = 0 := hm
    exact Submodule.mem_sup.mpr ⟨(w+f y,0),⟨w+f y,by
      change old (w+f y)=0
      rw [map_add,hf]
      exact hw,rfl⟩,u y,⟨y,rfl⟩,by
        change (w+f y,0)+(-f y,y)=(w,y)
        simp⟩
  · intro hm
    obtain ⟨_,⟨w,hw,rfl⟩,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
    rw [← he]
    change (old.coprod U) ((w,0) + u y) = 0
    change old (w + -f y) + U (0 + y) = 0
    rw [zero_add]
    change old w = 0 at hw
    rw [map_add,map_neg,hw,zero_add,hf,neg_add_cancel]

#print axioms shared_all_later_eigen_radials
end RectangularH3.SharedSpine
