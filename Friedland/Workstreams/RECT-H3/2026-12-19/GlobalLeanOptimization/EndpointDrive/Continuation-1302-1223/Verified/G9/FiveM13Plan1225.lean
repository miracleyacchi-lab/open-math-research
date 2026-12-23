import FiveM13RolePair01302
import FiveM13RolePair11302
import FiveM13RolePair21302

set_option maxRecDepth 4000
set_option maxHeartbeats 0
namespace RectangularH3.FiveM13Plan1225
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

theorem grid_of_four_masks1225
    (hw1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 1→ℂ, ∃ z : R→Fin 3→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 68 3) y) (liftMask (canonicalC 68 3 8 3) z)).mulVec)
    (hw2 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 1→ℂ, ∃ z : R→Fin 7→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 68 3) y) (liftMask (canonicalC 68 3 15 0) z)).mulVec)
    (hw3 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 3→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 68 13) y) (liftMask (canonicalC 68 13 8 1) z)).mulVec)
    (hw4 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 7→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 68 13) y) (liftMask (canonicalC 68 13 15 3) z)).mulVec) :
    GridSpan 5 26 31 68 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 26 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 31 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  apply dual_mask_role_transport1225 (canonicalC 68 (q s) (n t) (ell s t)) (canonicalB 68 (q s))
  · exact roles s t
  · fin_cases s <;> fin_cases t
    · exact hw1
    · exact hw2
    · exact hw2
    · exact hw2
    · exact hw2
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw4

#print axioms roles
#print axioms grid_of_four_masks1225
end RectangularH3.FiveM13Plan1225
