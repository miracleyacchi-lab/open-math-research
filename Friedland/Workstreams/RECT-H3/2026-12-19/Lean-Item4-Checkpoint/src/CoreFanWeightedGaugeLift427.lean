import CoreFanContactTensor286

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

/-- Lift the complete local quotient image and fix both radial gauges
without shrinking its dimension, and without altering its quotient
image. The physical radial kernel vectors must be supplied. -/
theorem fan_weighted_gauge_lift427
    {K B V W D : Type*} [Field K]
    [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]
    (F : B →ₗ[K] D) (hF : Function.Surjective F)
    (u : B →ₗ[K] V) (v : B →ₗ[K] W)
    (gx : Module.Dual K V) (gy : Module.Dual K W) (bx by' : B)
    (hFx : F bx=0) (hFy : F by'=0)
    (hx : gx (u bx)=1) (hy : gy (v by')=1)
    (hxy : gx (u by')=0) (hyx : gy (v bx)=0)
    (hPair : ∀ z : B, u z=0 → v z=0 → F z=0) :
    ∃ f : D →ₗ[K] B, F.comp f=LinearMap.id ∧
      (∀ d, gx (u (f d))=0 ∧ gy (v (f d))=0) ∧
      Function.Injective ((u.comp f).prod (v.comp f)) := by
  obtain ⟨g,hg⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  let f := g - ((gx.comp u).comp g).smulRight bx - ((gy.comp v).comp g).smulRight by'
  have hf (d : D) : F (f d)=d := by
    have hd : F (g d)=d := congrFun (congrArg DFunLike.coe hg) d
    simp [f,hd,hFx,hFy]
  refine ⟨f,LinearMap.ext hf,?_,?_⟩
  · intro d
    constructor <;> simp [f,hx,hy,hxy,hyx]
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro d hd
    have h₁ : u (f d)=0 := congrArg Prod.fst hd
    have h₂ : v (f d)=0 := congrArg Prod.snd hd
    rw [← hf d]
    exact hPair _ h₁ h₂

#print axioms fan_weighted_gauge_lift427
end RectangularH3.FortyEight.SmallWide
