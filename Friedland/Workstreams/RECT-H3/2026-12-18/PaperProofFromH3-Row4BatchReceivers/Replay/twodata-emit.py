#!/usr/bin/env python3
import json,re,sys
from pathlib import Path
d=json.loads(Path('Seat36Normalized188.json').read_bytes())
def arr(r):
    return '#['+','.join(map(str,r))+']'
def matrix(a):
    return '#[\n  '+',\n  '.join(arr(r) for r in a)+'\n]'
def ns(name):
    return f'''import TwoTicketNumeric188

namespace RectangularH3.SmallWide.Split188.{name}
open Matrix

'''
def check(name,c):
    n,k=c['n'],c['k']
    ds={'pivot':[r[:n] for r in c['A']],'free':[r[n:] for r in c['A']],
        'inverse':c['pivotInverse'],'upper':c['U']}
    return ns(name)+''.join(f'def {z} : Digits := {matrix(a)}\n\n' for z,a in ds.items())+f'''
set_option maxHeartbeats 4000000 in
private theorem checkPivot : ∀ i j : Fin {n},
    checkMul {n} pivot inverse i.val j.val = if i = j then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checkNormal : ∀ i : Fin {n}, ∀ j : Fin {k},
    (checkMul {n} pivot upper i.val j.val + digit free i.val j.val) % 65521 = 0 := by
  decide +kernel

theorem pivot_has_right_inverse :
    (matrixOf pivot : Matrix (Fin {n}) (Fin {n}) Q) * matrixOf inverse = 1 :=
  check_inverse_sound pivot inverse checkPivot

theorem normal_equation :
    (matrixOf pivot : Matrix (Fin {n}) (Fin {n}) Q) * matrixOf upper = -(matrixOf free : Matrix (Fin {n}) (Fin {k}) Q) :=
  check_normal_sound pivot upper free checkNormal

#print axioms pivot_has_right_inverse
#print axioms normal_equation
end RectangularH3.SmallWide.Split188.{name}
'''
for key,c in d['charts'].items():
    name=key[0].upper()+key[1:]
    Path('Seat36Chart'+name+'188.lean').write_text(check(name,c))
scale=d['scaleRows']; g=d['scaleGlobal']
Path('Seat36Scaling188.lean').write_text(ns('Scaling')+f'''
open RectangularH3.SmallWide.Split187

def norm : Digits := {matrix(d["normalizedSeat"])}
def factors : Array Nat := {arr([(a*g)%65521 for a in scale])}

private theorem eqEntry (i j : Fin 29) :
    (factors[i.val]! * digit norm i.val j.val) % 65521 = (exactValues[i.val]!)[j.val]! := by
  revert i j
  decide +kernel

private theorem factor_ne (i : Fin 29) : factors[i.val]! % 65521 ≠ 0 := by
  revert i
  decide +kernel

theorem archived_scaling (i j : Fin 29) :
    exactSeat36 i j = (factors[i.val]! : Q) * (matrixOf norm : Matrix (Fin 29) (Fin 29) Q) i j := by
  have hh := congrArg (fun n : Nat => (n : Q)) (eqEntry i j)
  simpa only [exactSeat36, matrixOf, ZMod.natCast_mod,Nat.cast_mul] using hh.symm

theorem factors_nonzero (i : Fin 29) : (factors[i.val]! : Q) ≠ 0 := by
  intro h
  apply factor_ne i
  simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val h

theorem normalized_det_ne_zero :
    (matrixOf norm : Matrix (Fin 29) (Fin 29) Q).det ≠ 0 := by
  have he : exactSeat36 = (Matrix.diagonal fun (i : Fin 29) => ((factors[i.val]! : Nat) : Q)) *
      (matrixOf norm : Matrix (Fin 29) (Fin 29) Q) := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact archived_scaling i j
  intro h
  apply exactSeat36_det_ne_zero
  rw [he, Matrix.det_mul, h, mul_zero]

#print axioms normalized_det_ne_zero
#print axioms archived_scaling
#print axioms factors_nonzero
end RectangularH3.SmallWide.Split188.Scaling
''')
Path('Seat36Raw188.lean').write_text(ns('Raw')+f'''
/-- The local witness reads only these three audited intervals.
Unused entries are zero; no claim is made for arbitrary chart guards. -/
def digitsRaw : Digits := {matrix(d["rawRows"])}

def localRow (i : Nat) : Option Nat :=
  if i < 84 then some i
  else if 539 ≤ i ∧ i < 548 then some (84+(i-539))
  else if 637 ≤ i ∧ i < 722 then some (93+(i-637))
  else none

def rawNat (i j : Nat) : Nat :=
  match localRow i with
  | some k => digit digitsRaw k j
  | none => 0

def sharedY : Matrix (Fin 722) (Fin 71) ℤ :=
  fun i j => rawNat i.val j.val

def sharedResidues : Matrix (Fin 722) (Fin 71) Q :=
  fun i j => rawNat i.val j.val

theorem shared_reduction :
    sharedY.map (Int.castRingHom Q) = sharedResidues := by
  ext i j
  simp [sharedY,sharedResidues]

theorem raw_zero_elsewhere (i j : Nat)
    (lo : ¬ i < 84) (middle : ¬ (539 ≤ i ∧ i < 548))
    (high : ¬ (637 ≤ i ∧ i < 722)) : rawNat i j = 0 := by
  simp [rawNat,localRow,lo,middle,high]

#print axioms shared_reduction
end RectangularH3.SmallWide.Split188.Raw
''')
def raw_link(name,base,n,k):
    mod='Seat36Chart'+name+'188'
    label,e={'Receiver':('receiver','er'),'Successor16':('ticket16.succ','ticket16.es'),
             'Successor15':('ticket15.succ','ticket15.es')}[name]
    return f'''import Seat36Raw188
import {mod}
import TwoTicketNormalize188
import Seat36Order188

namespace RectangularH3.SmallWide.Split188.Raw{name}
open Matrix RectangularH3.SmallWide.RepChart153
open RectangularH3.SmallWide.Split186

abbrev label : Fin {n} → Fin 722 := Seat36.{label}
abbrev e : Fin 71 ≃ Fin {n} ⊕ Fin {k} := Seat36.{e}

abbrev Z : Matrix (Fin {n}) (Fin 71) Q :=
  Raw.sharedResidues.submatrix label id

set_option maxHeartbeats 4000000 in
private theorem checkPivotRead : ∀ i j : Fin {n},
    Raw.rawNat (label i).val (e.symm (.inl j)).val = digit {name}.pivot i.val j.val := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checkFreeRead : ∀ i : Fin {n}, ∀ j : Fin {k},
    Raw.rawNat (label i).val (e.symm (.inr j)).val = digit {name}.free i.val j.val := by
  decide +kernel

theorem pivot_read : pivotLeft Z e = matrixOf {name}.pivot := by
  ext i j
  exact congrArg (fun a : Nat => (a : Q)) (checkPivotRead i j)

theorem free_read : pivotRight Z e = matrixOf {name}.free := by
  ext i j
  exact congrArg (fun a : Nat => (a : Q)) (checkFreeRead i j)

theorem normal_def :
    pivotLeft Z e * matrixOf {name}.upper = -pivotRight Z e := by
  rw [pivot_read,free_read]
  exact {name}.normal_equation

theorem nonzero_pivot : (pivotLeft Z e).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  rw [pivot_read]
  exact det_ne_of_rightInverse {name}.pivot_has_right_inverse

#print axioms normal_def
#print axioms nonzero_pivot
end RectangularH3.SmallWide.Split188.Raw{name}
'''
for args in [('Receiver',42,42,29),('Successor16',0,42,29),('Successor15',679,43,28)]:
    Path('Seat36Raw'+args[0]+'188.lean').write_text(raw_link(*args))
