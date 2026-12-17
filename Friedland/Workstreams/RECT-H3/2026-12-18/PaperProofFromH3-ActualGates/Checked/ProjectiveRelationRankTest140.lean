import ProjectiveGenuineRelation140
import ProjectiveContactRanks110

/-! Nonradial true dependence is an ordinary polynomial stacked-rank
test on the original marks, without involving the conormal or any
moving bases. This supplies the lower-open test used to propagate the
nonradial witness to all labels on one actual parameter configuration. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] in
private theorem rank_stack_radial140 {U V W N : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup N] [Module K N]
    [FiniteDimensional K U] [FiniteDimensional K N]
    (F : U →ₗ[K] W) (X : U →ₗ[K] V) (G : N →ₗ[K] V) :
    finrank K (LinearMap.range ((F.comp (LinearMap.fst K U N)).prod (X.coprod G))) =
      finrank K (LinearMap.range F) +
      finrank K ((((LinearMap.ker F).map X) ⊔ LinearMap.range G):Submodule K V) := by
  have hh := rank_projected_kernel (F.comp (LinearMap.fst K U N)) (X.coprod G)
  rw [projected_kernel_add_range,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (fun u => ⟨(u,0),rfl⟩),Submodule.map_top] at hh
  omega

omit [Infinite K] in
private theorem nonradial_iff_stack140 {U V W N : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup N] [Module K N]
    [FiniteDimensional K U] [FiniteDimensional K N] [FiniteDimensional K V]
    (F : U →ₗ[K] W) (X : U →ₗ[K] V) (G : N →ₗ[K] V) :
    (∃ u ∈ LinearMap.ker F, X u ∉ LinearMap.range G) ↔
      finrank K (LinearMap.range F) + finrank K (LinearMap.range G) <
      finrank K (LinearMap.range ((F.comp (LinearMap.fst K U N)).prod (X.coprod G))) := by
  rw [rank_stack_radial140]
  constructor
  · rintro ⟨u,hu,hXu⟩
    apply Nat.add_lt_add_left
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_sup_right ?_
    intro h
    apply hXu
    rw [h]
    exact Submodule.mem_sup_left ⟨u,hu,rfl⟩
  · intro h
    by_contra! hn
    have hle : (LinearMap.ker F).map X ≤ LinearMap.range G := by
      rintro v ⟨u,hu,rfl⟩
      exact hn u hu
    rw [sup_eq_right.mpr hle] at h
    exact (Nat.lt_irrefl _ h)

def relationPairLinear140 (x : I → A → K) (y : I → B → K) (i : I) :
    (I × Arms139 A B C → K) →ₗ[K] (A × B → K) where
  toFun u := relationPair140 x y u i
  map_add' u v := by
    funext p
    simp only [relationPair140,pairTangent139,Pi.add_apply]
    ring
  map_smul' a u := by
    funext p
    simp only [relationPair140,pairTangent139,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def radialLinear140 (x : I → A → K) (y : I → B → K) :
    (I → K) →ₗ[K] (A × B → K) where
  toFun v p := ∑ j, x j p.1*y j p.2*v j
  map_add' u v := by
    funext p
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a u := by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [Infinite K] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem radial_linear_range140 (x : I → A → K) (y : I → B → K) :
    LinearMap.range (radialLinear140 x y) = actualRadialSpan139 x y := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have h : radialLinear140 x y v =
        ∑ j, v j • (fun p : A × B => x j p.1*y j p.2) := by
      funext p
      simp only [radialLinear140,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    rw [h]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.single j 1,?_⟩
    funext p
    simp [radialLinear140,Pi.single_apply,mul_ite]

omit [Infinite K] [DecidableEq I] in
theorem actual_nonradial_stack_rank140
    (x : I → A → K) (y : I → B → K) (z : I → C → K) (i : I) :
    let F := (actualJacobian139 x y z).transpose.mulVecLin
    let X := relationPairLinear140 (C:=C) x y i
    let G := radialLinear140 x y
    (∃ u : I × Arms139 A B C → K,
      (actualJacobian139 x y z).transpose *ᵥ u=0 ∧
      relationPair140 x y u i ∉ actualRadialSpan139 x y) ↔
    (actualJacobian139 x y z).rank + finrank K (actualRadialSpan139 x y) <
      finrank K (LinearMap.range ((F.comp (LinearMap.fst K _ _)).prod (X.coprod G))) := by
  classical
  dsimp only
  have h := nonradial_iff_stack140 (actualJacobian139 x y z).transpose.mulVecLin
    (relationPairLinear140 (C:=C) x y i) (radialLinear140 x y)
  have hRank : finrank K (LinearMap.range (actualJacobian139 x y z).transpose.mulVecLin) =
      (actualJacobian139 x y z).rank := by
    rw [← Matrix.rank,Matrix.rank_transpose]
  rw [hRank,radial_linear_range140] at h
  exact h

#print axioms actual_nonradial_stack_rank140
end
end RectangularH3.Projective
