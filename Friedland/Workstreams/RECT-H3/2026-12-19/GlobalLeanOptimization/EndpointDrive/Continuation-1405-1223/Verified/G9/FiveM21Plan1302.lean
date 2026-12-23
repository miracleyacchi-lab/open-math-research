import FiveM21RolePair01302
import FiveM21RolePair11302
import FiveM21RolePair21302

set_option maxRecDepth 4000
set_option maxHeartbeats 0
namespace RectangularH3.FiveM21Plan1302
open MaskedPeriod1140
theorem roles (s : B) (t : C) (f : Bool × Bool) :
    rolesProp s t f := by
  fin_cases s
  · exact roles_pair01302 0 t f
  · exact roles_pair01302 1 t f
  · exact roles_pair11302 0 t f
  · exact roles_pair11302 1 t f
  · exact roles_pair21302 0 t f
  · exact roles_pair21302 1 t f

theorem grid_of_masks1302
    (hw0 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 7→ℂ, ∃ z : R→Fin 21→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 108 18) y) (liftMask (canonicalC 108 18 48 8) z)).mulVec)
    (hw1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 7→ℂ, ∃ z : R→Fin 5→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 108 18) y) (liftMask (canonicalC 108 18 12 2) z)).mulVec)
    : GridSpan 5 42 47 108 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 42 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 47 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  apply dual_mask_role_transport1225 (canonicalC 108 18 (num t) (ell t)) (canonicalB 108 18)
  · exact roles s t
  · fin_cases t <;> first | exact hw0 | exact hw1
#print axioms roles
#print axioms grid_of_masks1302
end RectangularH3.FiveM21Plan1302
