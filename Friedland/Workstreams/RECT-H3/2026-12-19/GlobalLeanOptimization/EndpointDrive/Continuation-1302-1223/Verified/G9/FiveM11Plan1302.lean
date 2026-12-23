import DualMaskedRoleTransport1225
import DualMaskedCanonical1225

set_option maxRecDepth 4000
set_option maxHeartbeats 0
namespace RectangularH3.FiveM11Plan1302
open MaskedPeriod1140
abbrev R := Fin 58
abbrev B := Fin 5
abbrev C := Fin 4
def lb (p : R) : B := if p.val ≤ 5 then 0 else if p.val ≤ 18 then 1 else if p.val ≤ 31 then 2 else if p.val ≤ 44 then 3 else 4
def lc (p : R) : C := if p.val ≤ 2 then 0 else if p.val ≤ 3 then 1 else if p.val ≤ 4 then 2 else if p.val ≤ 5 then 3 else if p.val ≤ 6 then 0 else if p.val ≤ 10 then 1 else if p.val ≤ 14 then 2 else if p.val ≤ 18 then 3 else if p.val ≤ 19 then 0 else if p.val ≤ 23 then 1 else if p.val ≤ 27 then 2 else if p.val ≤ 31 then 3 else if p.val ≤ 32 then 0 else if p.val ≤ 36 then 1 else if p.val ≤ 40 then 2 else if p.val ≤ 44 then 3 else if p.val ≤ 45 then 0 else if p.val ≤ 49 then 1 else if p.val ≤ 53 then 2 else 3
def width (s : B) : Nat := if s.val ≤ 0 then 2 else 5
def depth (t : C) : Nat := if t.val ≤ 0 then 3 else 8
def q (s : B) : Nat := if s.val ≤ 0 then 6 else 13
def n (t : C) : Nat := if t.val ≤ 0 then 7 else 17
def ell (s : B) (t : C) : Nat := if s.val ≤ 0 then if t.val ≤ 0 then 3 else 1 else if t.val ≤ 0 then 1 else 4

theorem roles (s : B) (t : C) (f : Bool × Bool) :
    Fintype.card {p : R // maskRole (dualLabels lc t) (dualLabels lb s) p = f} =
    Fintype.card {p : R // maskRole (canonicalC 58 (q s) (n t) (ell s t)) (canonicalB 58 (q s)) p = f} := by
  revert s t f
  decide +kernel

theorem grid_of_masks1302
    (hw1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 2→ℂ, ∃ z : R→Fin 3→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 58 6) y)
        (liftMask (canonicalC 58 6 7 3) z)).mulVec)
    (hw2 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 2→ℂ, ∃ z : R→Fin 8→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 58 6) y)
        (liftMask (canonicalC 58 6 17 1) z)).mulVec)
    (hw3 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 3→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 58 13) y)
        (liftMask (canonicalC 58 13 7 1) z)).mulVec)
    (hw4 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 5→ℂ, ∃ z : R→Fin 8→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 58 13) y)
        (liftMask (canonicalC 58 13 17 4) z)).mulVec)
    : GridSpan 5 22 27 58 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 22 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 27 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  apply dual_mask_role_transport1225 (canonicalC 58 (q s) (n t) (ell s t)) (canonicalB 58 (q s))
  · exact roles s t
  · fin_cases s <;> fin_cases t
    · exact hw1
    · exact hw2
    · exact hw2
    · exact hw2
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4
    · exact hw3
    · exact hw4
    · exact hw4
    · exact hw4

#print axioms roles
#print axioms grid_of_masks1302
end RectangularH3.FiveM11Plan1302
