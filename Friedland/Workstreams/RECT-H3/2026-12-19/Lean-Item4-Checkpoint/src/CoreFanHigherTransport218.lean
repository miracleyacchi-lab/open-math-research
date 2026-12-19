import CoreFanHigherIterate213

/-! A common quotient-coordinate change does not alter a single
physical kernel product or mark. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

universe u
variable {K I V Q W : Type u} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]
  [AddCommGroup W] [Module K W]

theorem higherProducts_postEquiv218 (f : (I → V) →ₗ[K] Q) (e : Q ≃ₗ[K] W)
    (h : HigherAllProducts213 f) :
    HigherAllProducts213 (e.toLinearMap.comp f) := by
  obtain ⟨ho,J,b,hb⟩ := h
  have he : f.ker = (e.toLinearMap.comp f).ker := by
    ext z
    simp only [LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe]
    constructor
    · intro h
      rw [h,map_zero]
    · intro h
      exact e.injective (h.trans (map_zero e).symm)
  let T := LinearEquiv.ofEq _ _ he
  refine ⟨e.surjective.comp ho,J,b.map T,fun j => ?_⟩
  obtain ⟨a,v,hav⟩ := hb j
  refine ⟨a,v,?_⟩
  rw [Basis.map_apply]
  exact hav

#print axioms higherProducts_postEquiv218
end RectangularH3.FortyEight.SmallWide
