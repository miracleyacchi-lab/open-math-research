import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace RectangularH3.SharedSpine
open Module LinearMap
variable {K G U A : Type} [Field K] [Fintype G]
  [AddCommGroup U] [Module K U] [AddCommGroup A] [Module K A]

/-- The physical simultaneous FULL_MULTIBATCH §2 quotient, subtracting all
other batches from the original first-batch components. -/
noncomputable def fullMultibatchGlue (C : G → A →ₗ[K] U) :
    (U × (G → A)) →ₗ[K] U :=
  fst K U (G → A) - (∑ g, (C g).comp (proj g)).comp (snd K U (G → A))

noncomputable def fullMultibatchGraph (C : G → A →ₗ[K] U) :
    (G → A) →ₗ[K] U × (G → A) :=
  (∑ g, (C g).comp (proj g)).prod (LinearMap.id)

theorem fullMultibatchGlue_ker (C : G → A →ₗ[K] U) :
    ker (fullMultibatchGlue C) = range (fullMultibatchGraph C) := by
  ext x
  simp only [mem_ker, mem_range, fullMultibatchGlue, fullMultibatchGraph,
    sub_apply, fst_apply, comp_apply, snd_apply, prod_apply, sub_eq_zero]
  constructor
  · intro h
    exact ⟨x.2, Prod.ext h.symm rfl⟩
  · rintro ⟨a,ha⟩
    have h₁ := congrArg Prod.fst ha
    have h₂ := congrArg Prod.snd ha
    change (∑ g, (C g).comp (proj g)) a = x.1 at h₁
    change a = x.2 at h₂
    rw [h₂] at h₁
    exact h₁.symm

theorem fullMultibatchGlue_first (C : G → A →ₗ[K] U) (u : U) :
    fullMultibatchGlue C (u,0) = u := by simp [fullMultibatchGlue]

theorem fullMultibatchGlue_other [DecidableEq G] (C : G → A →ₗ[K] U)
    (g : G) (u : U) (v : A) :
    fullMultibatchGlue C (u,Pi.single g v) = u - C g v := by
  simp only [fullMultibatchGlue, sub_apply, fst_apply, comp_apply, snd_apply, sum_apply]
  congr 1
  rw [Finset.sum_eq_single g (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (fun hg => (hg (Finset.mem_univ g)).elim)]
  simp

#print axioms fullMultibatchGlue_ker
#print axioms fullMultibatchGlue_other
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Module LinearMap
/-- FULL_MULTIBATCH §2: solve the original three physical row equations on one
linear section. The first graph component is the actual image of the solved
second coordinate, not a freely substituted value. -/
theorem fullMultibatch_actual_graph_section
    {K Y D A Z : Type} [Field K] [AddCommGroup Y] [Module K Y]
    [AddCommGroup D] [Module K D] [AddCommGroup A] [Module K A]
    [AddCommGroup Z] [Module K Z]
    (lam : K) (A₁ A_g : Y →ₗ[K] Y) (P₁ : Y →ₗ[K] D) (P_g : Y →ₗ[K] A)
    (restrict : Y →ₗ[K] Z) (target : A →ₗ[K] Z) (J : A →ₗ[K] D)
    (hs : Function.Surjective
      ((restrict.comp (lam • LinearMap.id + A₁ + A_g)).prod (P₁.prod P_g))) :
    ∃ y : A →ₗ[K] Y, ∃ G : A →ₗ[K] Y, Function.Injective y ∧
      G = (lam • LinearMap.id + A₁ + A_g).comp y ∧
      restrict.comp G = target ∧ P₁.comp y = J ∧ P_g.comp y = LinearMap.id := by
  let L : Y →ₗ[K] Y := lam • LinearMap.id + A₁ + A_g
  let M := (restrict.comp L).prod (P₁.prod P_g)
  let b := target.prod (J.prod LinearMap.id)
  obtain ⟨s,hs'⟩ := M.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let y := s.comp b
  have hy (v : A) : M (y v) = b v := LinearMap.congr_fun hs' (b v)
  have h₂ (v : A) : P_g (y v) = v := congrArg (fun z : Z × D × A => z.2.2) (hy v)
  refine ⟨y,L.comp y, ?_,rfl,?_,?_,?_⟩
  · intro v w he
    simpa only [h₂] using congrArg P_g he
  · ext v
    exact congrArg Prod.fst (hy v)
  · ext v
    exact congrArg (fun z : Z × D × A => z.2.1) (hy v)
  · ext v
    exact h₂ v
#print axioms fullMultibatch_actual_graph_section
end RectangularH3.SharedSpine
