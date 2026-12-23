import DualMaskedRoleTransport1225
import DualMaskedCanonical1225

namespace RectangularH3.FiveM21Plan1302
open MaskedPeriod1140
abbrev R := Fin 108
abbrev B := Fin 6
abbrev C := Fin 3
def er : R ≃ B × Fin 18 := (finProdFinEquiv : Fin 6 × Fin 18 ≃ Fin (6*18)).symm
def lb (p : R) : B := (er p).1
def lc (p : R) : C := if (er p).2.val < 8 then 0 else if (er p).2.val < 16 then 1 else 2
def width (_ : B) := 7
def depth (t : C) := if t.val = 0 then 21 else if t.val = 1 then 21 else 5
def num (t : C) := if t.val = 0 then 48 else if t.val = 1 then 48 else 12
def ell (t : C) := if t.val = 0 then 8 else if t.val = 1 then 8 else 2

def rolesProp (s : B) (t : C) (f : Bool × Bool) : Prop :=
    Fintype.card {p : R // maskRole (dualLabels lc t) (dualLabels lb s) p = f} =
    Fintype.card {p : R // maskRole (canonicalC 108 18 (num t) (ell t)) (canonicalB 108 18) p = f} 
instance (s : B) (t : C) (f : Bool × Bool) : Decidable (rolesProp s t f) := by
  unfold rolesProp
  infer_instance
end RectangularH3.FiveM21Plan1302
