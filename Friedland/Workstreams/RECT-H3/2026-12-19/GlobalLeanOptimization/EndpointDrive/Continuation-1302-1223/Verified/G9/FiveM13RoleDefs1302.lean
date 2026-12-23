import DualMaskedRoleTransport1225
import DualMaskedCanonical1225

set_option maxRecDepth 4000
set_option maxHeartbeats 0

namespace RectangularH3.FiveM13Plan1225
open MaskedPeriod1140
abbrev R := Fin 68
abbrev B := Fin 6
abbrev C := Fin 5
def lb (p : R) : B :=
  if p.val < 3 then 0 else ⟨(p.val-3)/13+1,by have := p.isLt; omega⟩
def lc (p : R) : C :=
  if p.val < 3 ∨ (p.val-3)%13=0 then 0
  else ⟨((p.val-3)%13-1)/3+1,by omega⟩
def width (s : B) := if s.val=0 then 1 else 5
def depth (t : C) := if t.val=0 then 3 else 7
def q (s : B) := if s.val=0 then 3 else 13
def n (t : C) := if t.val=0 then 8 else 15
def ell (s : B) (t : C) :=
  if s.val=0 then (if t.val=0 then 3 else 0)
  else (if t.val=0 then 1 else 3)

def rolesProp (s : B) (t : C) (f : Bool × Bool) : Prop :=
    Fintype.card {p : R // maskRole (dualLabels lc t) (dualLabels lb s) p = f} =
    Fintype.card {p : R // maskRole (canonicalC 68 (q s) (n t) (ell s t)) (canonicalB 68 (q s)) p = f}
instance (s : B) (t : C) (f : Bool × Bool) : Decidable (rolesProp s t f) := by
  unfold rolesProp
  infer_instance
end RectangularH3.FiveM13Plan1225
