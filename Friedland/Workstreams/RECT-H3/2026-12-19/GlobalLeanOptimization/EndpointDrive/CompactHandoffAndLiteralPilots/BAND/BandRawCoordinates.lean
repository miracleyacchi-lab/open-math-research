import BandEndpointInput
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.LowDeficit.BAND

def EndpointInput.L (x : EndpointInput) : Nat := x.a + x.b - 2
def EndpointInput.f (x : EndpointInput) : Nat := x.e - x.L
def EndpointInput.r (x : EndpointInput) : Nat := x.a*x.b - x.e

def pmNext (s : Nat) : Nat := s * 48271 % 2147483647

/-- State after advancing the source exactly once for each emitted entry. -/
def pmTape (seed length : Nat) : Array Nat :=
  ((List.range length).foldl (fun (p : Nat × Array Nat) _ =>
    let n := pmNext p.1
    (n, p.2.push n)) (seed, #[])).2

def EndpointInput.windowCount (x : EndpointInput) : Nat :=
  (x.c*x.f + x.L-1) / x.L

/-- Same index convention as quick.cpp: lo is the previous right cut after
subtracting lag, while stop is the *new* upper bound after adding lag. -/
def EndpointInput.winStart (x : EndpointInput) (j : Nat) : Nat :=
  if j = 0 then 0 else (j*x.L-x.lag)/x.f

def EndpointInput.winEnd (x : EndpointInput) (j : Nat) : Nat :=
  min x.c (((j+1)*x.L+x.lag+x.f-1)/x.f)

def EndpointInput.windowOffset (x : EndpointInput) (j : Nat) : Nat :=
  ((List.range j).map fun l => x.winEnd l - x.winStart l).sum

def EndpointInput.drawCount (x : EndpointInput) : Nat :=
  x.r*x.L + x.windowOffset x.windowCount

def EndpointInput.tape (x : EndpointInput) : Array Nat :=
  pmTape x.seed x.drawCount

/-- Source state before the first draw is number zero. Indexing a draw uses
state i+1, as in the original C++ generator. This is the coordinate spec;
the materialized array is an independent representation for receipts. -/
def pmState (seed : Nat) : Nat → Nat
  | 0 => seed
  | n+1 => pmNext (pmState seed n)

def EndpointInput.draw (x : EndpointInput) (i : Nat) : Nat :=
  pmState x.seed (i+1)

def EndpointInput.coordX (x : EndpointInput) (t : Fin x.r) (i : Fin x.a) : ZMod 1009 :=
  if i.val = 0 then 1 else
    ((x.draw (t.val*x.L+i.val-1) % 1009 : Nat) : ZMod 1009)

def EndpointInput.coordY (x : EndpointInput) (t : Fin x.r) (i : Fin x.b) : ZMod 1009 :=
  if i.val = 0 then 1 else
    ((x.draw (t.val*x.L+(x.a-1)+i.val-1) % 1009 : Nat) : ZMod 1009)

def EndpointInput.bandWeight (x : EndpointInput) (j i : Nat) : Nat :=
  1 + x.draw (x.r*x.L + x.windowOffset j + (i-x.winStart j)) % 1008

def EndpointInput.coordZ (x : EndpointInput) (t : Fin x.r) (i : Fin x.c) : ZMod 1009 :=
  if t.val < x.c then
    if t.val = i.val then 1 else 0
  else
    let j := t.val - x.c
    if j < x.windowCount then
      if x.winStart j ≤ i.val ∧ i.val < x.winEnd j then
        ((x.bandWeight j i.val : Nat) : ZMod 1009)
      else 0
    else
      if i.val = 0 then 1 else 0

/-- First archived literal BAND request; no rank claim. -/
def pilot1395 : EndpointInput := ⟨13,13,95,34,1,0,32,950⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem pilot1395_geometry_input :
    pilot1395.r = 135 ∧ pilot1395.windowCount = 40 ∧
    pilot1395.bandWeight 0 0 = 673 ∧
    pilot1395.bandWeight 0 1 = 894 ∧
    pilot1395.bandWeight 0 2 = 825 ∧
    pilot1395.bandWeight 39 93 = 322 ∧
    pilot1395.bandWeight 39 94 = 790 := by
  decide +kernel

#print axioms pilot1395_geometry_input
end RectangularH3.LowDeficit.BAND
