import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.EquivFin

/-! Exact label decomposition of G49A's addition-by-v shift for the
actual odd SIX_ONE receivers ell=6,7. A finite symbolic list of shift
labels is checked, never any width or tensor rank. -/
namespace RectangularH3.FirstAxes.SixOne

abbrev cycleLabels (n v : ℕ) := Fin (n / Nat.gcd n v) × Fin (Nat.gcd n v)

def cycleIndex (n v : ℕ) [NeZero n] (p : cycleLabels n v) : Fin n :=
  Fin.ofNat n (p.2.val + v*p.1.val)

def cycleRotate (n v : ℕ) : Equiv.Perm (cycleLabels n v) :=
  Equiv.prodCongrLeft (fun _ => finRotate (n / Nat.gcd n v))

theorem shift6_bij (v : Fin 6) : Function.Bijective (cycleIndex 6 v.val) := by
  revert v
  decide

theorem shift7_bij (v : Fin 7) : Function.Bijective (cycleIndex 7 v.val) := by
  revert v
  decide

theorem shift6_step (v : Fin 6) (p : cycleLabels 6 v.val) :
    cycleIndex 6 v.val (cycleRotate 6 v.val p) = cycleIndex 6 v.val p + v := by
  revert v p
  decide

theorem shift7_step (v : Fin 7) (p : cycleLabels 7 v.val) :
    cycleIndex 7 v.val (cycleRotate 7 v.val p) = cycleIndex 7 v.val p + v := by
  revert v p
  decide

noncomputable def exactCycle6 (v : Fin 6) : cycleLabels 6 v.val ≃ Fin 6 :=
  Equiv.ofBijective _ (shift6_bij v)

noncomputable def exactCycle7 (v : Fin 7) : cycleLabels 7 v.val ≃ Fin 7 :=
  Equiv.ofBijective _ (shift7_bij v)

theorem exactCycle6_conj (v : Fin 6) :
    (cycleRotate 6 v.val).trans (exactCycle6 v) =
      (exactCycle6 v).trans (Equiv.addRight v) := Equiv.ext (shift6_step v)

theorem exactCycle7_conj (v : Fin 7) :
    (cycleRotate 7 v.val).trans (exactCycle7 v) =
      (exactCycle7 v).trans (Equiv.addRight v) := Equiv.ext (shift7_step v)

#print axioms exactCycle6_conj
#print axioms exactCycle7_conj
end RectangularH3.FirstAxes.SixOne
