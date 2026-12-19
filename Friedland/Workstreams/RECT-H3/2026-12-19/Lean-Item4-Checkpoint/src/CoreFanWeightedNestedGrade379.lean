import CoreFanContactTensor286

/-! A filtered tensor term read inside the previous coefficient space
has exactly its original rank. This is independent of a choice of
complements for the actual nested coefficient flags. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct

theorem fan_weighted_finrank_comap_range379
    {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    (N : Submodule K Y) (f : X →ₗ[K] Y) (hf : Function.Injective f) :
    finrank K ↥(N ⊓ range f)=finrank K (N.comap f) := by
  let g := f.domRestrict (N.comap f)
  have hRange : range g=N ⊓ range f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.property,⟨x.val,rfl⟩⟩
    · rintro ⟨hy,⟨x,rfl⟩⟩
      exact ⟨⟨x,hy⟩,rfl⟩
  rw [← hRange]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

theorem fan_weighted_nested_grade_rank379
    {K V S W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    [AddCommGroup W] [Module K W]
    (B : Submodule K V) (A : (V ⊗[K] S) →ₗ[K] W) (M : Submodule K W) :
    finrank K ↥(M.comap A ⊓ range (B.subtype.rTensor S)) =
      finrank K (M.comap (A.comp (B.subtype.rTensor S))) := by
  obtain ⟨p,hp⟩ := B.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr B.injective_subtype)
  have hI : (p.rTensor S).comp (B.subtype.rTensor S) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hp,LinearMap.rTensor_id]
  have hInj : Function.Injective (B.subtype.rTensor S) := by
    intro u v h
    have he := congrArg (p.rTensor S) h
    change ((p.rTensor S).comp (B.subtype.rTensor S)) u =
      ((p.rTensor S).comp (B.subtype.rTensor S)) v at he
    simpa only [hI,LinearMap.id_apply] using he
  have h := fan_weighted_finrank_comap_range379 (M.comap A) _ hInj
  exact h

#print axioms fan_weighted_finrank_comap_range379
#print axioms fan_weighted_nested_grade_rank379
end RectangularH3.FortyEight.SmallWide
