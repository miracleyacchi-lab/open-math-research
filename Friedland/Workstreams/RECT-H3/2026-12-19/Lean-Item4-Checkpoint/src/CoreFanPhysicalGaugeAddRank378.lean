import CoreFanPhysicalGaugeRank377

/-! The common-gauge rank and the true tested radial-relation rank add
exactly. The second number measures the remaining geometric obligation,
rather than demanding full ambient record dominance. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {K D V W T : Type*} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup T] [Module K T]

theorem physical_test_gauge_add_rank378
    [FiniteDimensional K D] [FiniteDimensional K V] [FiniteDimensional K W]
    (F : D →ₗ[K] V) (P : V →ₗ[K] W) (hP : Function.Surjective P)
    (d : T →ₗ[K] (D →ₗ[K] W)) :
    let rel : T →ₗ[K] (ker F →ₗ[K] W) :=
      { toFun := fun t => (d t).comp (ker F).subtype
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    finrank K (range (d.coprod (physicalTestGauge375 F P))) =
      finrank K (range F) * finrank K W + finrank K (range rel) := by
  let g := physicalTestGauge375 F P
  let J := d.coprod g
  let M := range J
  let restrict : (D →ₗ[K] W) →ₗ[K] (ker F →ₗ[K] W) :=
    { toFun := fun Y => Y.comp (ker F).subtype
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let ρ := restrict.comp M.subtype
  have hg (A : V →ₗ[K] V) : restrict (g A) = 0 := by
    ext x
    have hx : F x = 0 := mem_ker.mp x.property
    change P (A (F x)) = 0
    simp [hx]
  have hr : range ρ = range (restrict.comp d) := by
    ext y
    constructor
    · rintro ⟨⟨Y,⟨⟨t,A⟩,rfl⟩⟩,rfl⟩
      refine ⟨t,?_⟩
      change restrict (d t) = restrict (d t + g A)
      rw [map_add,hg,add_zero]
    · rintro ⟨t,rfl⟩
      refine ⟨⟨J (t,0),⟨(t,0),rfl⟩⟩,?_⟩
      change restrict (d t + g 0) = restrict (d t)
      rw [map_zero,add_zero]
  let kLift := M.subtype.comp (ker ρ).subtype
  have hI : Function.Injective kLift := Subtype.val_injective.comp Subtype.val_injective
  have hk : range kLift = range g := by
    ext y
    constructor
    · rintro ⟨⟨⟨Y,hY⟩,hK⟩,rfl⟩
      have hkY : restrict Y = 0 := mem_ker.mp hK
      have hh : ker F ≤ ker Y := by
        intro x hx
        exact mem_ker.mpr (LinearMap.congr_fun hkY ⟨x,hx⟩)
      let Yq := (ker F).liftQ Y hh
      let Yr := Yq.comp F.quotKerEquivRange.symm.toLinearMap
      obtain ⟨L,hL⟩ := Yr.exists_extend
      obtain ⟨s,hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
      refine ⟨s.comp L,?_⟩
      ext x
      have hx : F x ∈ range F := ⟨x,rfl⟩
      have hx' := LinearMap.congr_fun hL (⟨F x,hx⟩ : range F)
      change L (F x) = Yq (F.quotKerEquivRange.symm ⟨F x,hx⟩) at hx'
      rw [LinearMap.quotKerEquivRange_symm_apply_image] at hx'
      change P (s (L (F x))) = Y x
      rw [show P (s (L (F x))) = L (F x) from LinearMap.congr_fun hs _,hx']
      rfl
    · rintro ⟨A,rfl⟩
      have hgA : g A ∈ M := by exact ⟨(0,A),by change d 0 + g A = g A; simp⟩
      have hker : (⟨g A,hgA⟩ : M) ∈ ker ρ := mem_ker.mpr (hg A)
      exact ⟨⟨⟨g A,hgA⟩,hker⟩,rfl⟩
  have hkr : finrank K (ker ρ) = finrank K (range g) := by
    rw [← hk,LinearMap.finrank_range_of_inj hI]
  have hRank := ρ.finrank_range_add_finrank_ker
  rw [hr,hkr,physical_test_gauge_exact_rank377 F P hP,add_comm] at hRank
  exact hRank.symm

#print axioms physical_test_gauge_add_rank378
end
end RectangularH3.FortyEight.SmallWide
