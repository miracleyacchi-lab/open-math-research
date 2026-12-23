import DualMaskedRoleTransport1225
import DualMaskedCanonical1225

set_option maxRecDepth 4000
set_option maxHeartbeats 0
namespace RectangularH3.FiveM16Plan1302
open MaskedPeriod1140
abbrev R := Fin 83
abbrev B := Fin 3
abbrev C := Fin 5
def lb (p : R) : B := if p.val ≤ 10 then 0 else if p.val ≤ 46 then 1 else 2
def lc (p : R) : C := if p.val ≤ 2 then 0 else if p.val ≤ 4 then 1 else if p.val ≤ 6 then 2 else if p.val ≤ 8 then 3 else if p.val ≤ 10 then 4 else if p.val ≤ 19 then 1 else if p.val ≤ 28 then 2 else if p.val ≤ 37 then 3 else if p.val ≤ 46 then 4 else if p.val ≤ 55 then 1 else if p.val ≤ 64 then 2 else if p.val ≤ 73 then 3 else 4
def width (s : B) : Nat := if s.val ≤ 0 then 4 else 14
def depth (t : C) : Nat := if t.val ≤ 0 then 1 else 9
def q (s : B) : Nat := if s.val ≤ 0 then 11 else 36
def n (t : C) : Nat := if t.val ≤ 0 then 3 else 20
def ell (s : B) (t : C) : Nat := if s.val ≤ 0 then if t.val ≤ 0 then 3 else 2 else if t.val ≤ 0 then 0 else 9

theorem roles (s : B) (t : C) (f : Bool × Bool) :
    Fintype.card {p : R // maskRole (dualLabels lc t) (dualLabels lb s) p = f} =
    Fintype.card {p : R // maskRole (canonicalC 83 (q s) (n t) (ell s t)) (canonicalB 83 (q s)) p = f} := by
  revert s t f
  decide +kernel

theorem grid_of_masks1302
    (hw1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 4→ℂ, ∃ z : R→Fin 1→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 83 11) y)
        (liftMask (canonicalC 83 11 3 3) z)).mulVec)
    (hw2 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 4→ℂ, ∃ z : R→Fin 9→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 83 11) y)
        (liftMask (canonicalC 83 11 20 2) z)).mulVec)
    (hw3 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 14→ℂ, ∃ z : R→Fin 1→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 83 36) y)
        (liftMask (canonicalC 83 36 3 0) z)).mulVec)
    (hw4 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 14→ℂ, ∃ z : R→Fin 9→ℂ,
      Function.Surjective (tangentMatrix x (liftMask (canonicalB 83 36) y)
        (liftMask (canonicalC 83 36 20 9) z)).mulVec)
    : GridSpan 5 32 37 83 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 32 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 37 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  apply dual_mask_role_transport1225 (canonicalC 83 (q s) (n t) (ell s t)) (canonicalB 83 (q s))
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

#print axioms roles
#print axioms grid_of_masks1302
end RectangularH3.FiveM16Plan1302
