import CoreFanPhysicalDerivDescend457
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.FortyEight.SmallWide

/-- The fraction differentiation formula is independent of
representatives. Used in place of a localization/Étale rebuild. -/
theorem physical_frac_deriv_well_defined462 {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) (d : R → K)
    (hd : ∀ a b, d (a*b) = f a*d b+f b*d a)
    (a b c e : R) (hb : f b≠0) (he : f e≠0)
    (h : f a / f b = f c / f e) :
    (f b*d a-f a*d b)/(f b)^2 = (f e*d c-f c*d e)/(f e)^2 := by
  have hh := (div_eq_div_iff hb he).mp h
  have ee : a*e=c*b := hf (by simpa only [map_mul] using hh)
  have hδ := congrArg d ee
  simp only [hd] at hδ
  apply (div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ he)).mpr
  linear_combination f b*f e*hδ - (f e*d b+f b*d e)*hh

#print axioms physical_frac_deriv_well_defined462
end RectangularH3.FortyEight.SmallWide
