import DualMaskedRoleTransport1225
import DualMaskedCanonical1225

namespace RectangularH3.FiveM15Plan1225
open MaskedPeriod1140
abbrev R := Fin 78
abbrev B := Fin 6
abbrev C := Fin 4
def er : R ≃ B × Fin 13 := (finProdFinEquiv : Fin 6 × Fin 13 ≃ Fin (6*13)).symm
def lb (p : R) : B := (er p).1
def lc (p : R) : C := if (er p).2.val < 4 then 0 else if (er p).2.val < 8 then 1 else if (er p).2.val < 12 then 2 else 3
def width (_ : B) := 5
def depth (t : C) := if t.val = 0 then 11 else if t.val = 1 then 11 else if t.val = 2 then 11 else 2
def num (t : C) := if t.val = 0 then 24 else if t.val = 1 then 24 else if t.val = 2 then 24 else 6
def ell (t : C) := if t.val = 0 then 4 else if t.val = 1 then 4 else if t.val = 2 then 4 else 1

theorem roles (s : B) (t : C) (f : Bool × Bool) :
    Fintype.card {p : R // maskRole (dualLabels lc t) (dualLabels lb s) p = f} =
    Fintype.card {p : R // maskRole (canonicalC 78 13 (num t) (ell t)) (canonicalB 78 13) p = f} := by
  revert s t f
  decide +kernel

theorem grid_of_masks1225
    (hw0 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 11→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 78 13) y) (liftMask (canonicalC 78 13 24 4) z)).mulVec)
    (hw1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 2→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 78 13) y) (liftMask (canonicalC 78 13 6 1) z)).mulVec)
    : GridSpan 5 30 35 78 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 30 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 35 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  apply dual_mask_role_transport1225 (canonicalC 78 13 (num t) (ell t)) (canonicalB 78 13)
  · exact roles s t
  · fin_cases t <;> first | exact hw0 | exact hw1
#print axioms roles
#print axioms grid_of_masks1225
end RectangularH3.FiveM15Plan1225
