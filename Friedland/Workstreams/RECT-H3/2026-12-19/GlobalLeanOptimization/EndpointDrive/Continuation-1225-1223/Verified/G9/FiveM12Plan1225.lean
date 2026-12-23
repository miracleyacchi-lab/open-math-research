import DualMaskedRoleTransport1225
import DualMaskedCanonical1225

namespace RectangularH3.FiveM12Plan1225
open MaskedPeriod1140
abbrev R := Fin 63
abbrev B := Fin 3
abbrev C := Fin 5
def er : R ≃ B × Fin 21 := (finProdFinEquiv : Fin 3 × Fin 21 ≃ Fin (3*21)).symm
def lb (p : R) : B := (er p).1
def lc (p : R) : C := if (er p).2.val < 5 then 0 else if (er p).2.val < 10 then 1 else if (er p).2.val < 15 then 2 else if (er p).2.val < 20 then 3 else 4
def width (_ : B) := 8
def depth (t : C) := if t.val = 0 then 7 else if t.val = 1 then 7 else if t.val = 2 then 7 else if t.val = 3 then 7 else 1
def num (t : C) := if t.val = 0 then 15 else if t.val = 1 then 15 else if t.val = 2 then 15 else if t.val = 3 then 15 else 3
def ell (t : C) := if t.val = 0 then 5 else if t.val = 1 then 5 else if t.val = 2 then 5 else if t.val = 3 then 5 else 1

theorem roles (s : B) (t : C) (f : Bool × Bool) :
    Fintype.card {p : R // maskRole (dualLabels lc t) (dualLabels lb s) p = f} =
    Fintype.card {p : R // maskRole (canonicalC 63 21 (num t) (ell t)) (canonicalB 63 21) p = f} := by
  revert s t f
  decide +kernel

theorem grid_of_masks1225
    (hw0 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 8→ℂ, ∃ z : R→Fin 7→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 63 21) y) (liftMask (canonicalC 63 21 15 5) z)).mulVec)
    (hw1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 8→ℂ, ∃ z : R→Fin 1→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 63 21) y) (liftMask (canonicalC 63 21 3 1) z)).mulVec)
    : GridSpan 5 24 29 63 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 24 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 29 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  apply dual_mask_role_transport1225 (canonicalC 63 21 (num t) (ell t)) (canonicalB 63 21)
  · exact roles s t
  · fin_cases t <;> first | exact hw0 | exact hw1
#print axioms roles
#print axioms grid_of_masks1225
end RectangularH3.FiveM12Plan1225
