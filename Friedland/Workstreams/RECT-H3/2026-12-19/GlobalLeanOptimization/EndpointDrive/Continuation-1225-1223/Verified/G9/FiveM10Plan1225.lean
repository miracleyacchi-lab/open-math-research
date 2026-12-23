import DualMaskedRoleTransport1225
import DualMaskedCanonical1225

set_option maxRecDepth 4000
set_option maxHeartbeats 0

namespace RectangularH3.FiveM10Plan1225
open MaskedPeriod1140
abbrev R := Fin 53
abbrev B := Fin 4
abbrev C := Fin 3
def lb (p : R) : B :=
  if p.val < 13 then 0 else if p.val < 27 then 1 else if p.val < 40 then 2 else 3
def lc (p : R) : C :=
  if p.val < 5 then 0 else if p.val < 10 then 1 else if p.val < 13 then 2
  else if p.val < 17 then 0 else if p.val < 21 then 1 else if p.val < 27 then 2
  else if p.val < 32 then 0 else if p.val < 37 then 1 else if p.val < 40 then 2
  else if p.val < 45 then 0 else if p.val < 50 then 1 else 2
def width (_ : B) := 5
def depth (t : C) := if t.val = 2 then 7 else 9
def q (s : B) := if s.val = 1 then 14 else 13
def n (t : C) := if t.val = 2 then 15 else 19
def ell (s : B) (t : C) :=
  if s.val=1 then (if t.val=2 then 6 else 4)
  else (if t.val=2 then 3 else 5)

theorem roles (s : B) (t : C) (f : Bool × Bool) :
    Fintype.card {p : R // maskRole (dualLabels lc t) (dualLabels lb s) p = f} =
    Fintype.card {p : R // maskRole (canonicalC 53 (q s) (n t) (ell s t)) (canonicalB 53 (q s)) p = f} := by
  revert s t f
  decide +kernel

theorem grid_of_four_masks1225
    (hw1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 7→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 53 13) y) (liftMask (canonicalC 53 13 15 3) z)).mulVec)
    (hw2 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 7→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 53 14) y) (liftMask (canonicalC 53 14 15 6) z)).mulVec)
    (hw3 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 9→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 53 13) y) (liftMask (canonicalC 53 13 19 5) z)).mulVec)
    (hw4 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 9→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 53 14) y) (liftMask (canonicalC 53 14 19 4) z)).mulVec) :
    GridSpan 5 20 25 53 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 20 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 25 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  apply dual_mask_role_transport1225 (canonicalC 53 (q s) (n t) (ell s t)) (canonicalB 53 (q s))
  · exact roles s t
  · fin_cases s <;> fin_cases t
    · exact hw3
    · exact hw3
    · exact hw1
    · exact hw4
    · exact hw4
    · exact hw2
    · exact hw3
    · exact hw3
    · exact hw1
    · exact hw3
    · exact hw3
    · exact hw1

#print axioms roles
#print axioms grid_of_four_masks1225
end RectangularH3.FiveM10Plan1225
