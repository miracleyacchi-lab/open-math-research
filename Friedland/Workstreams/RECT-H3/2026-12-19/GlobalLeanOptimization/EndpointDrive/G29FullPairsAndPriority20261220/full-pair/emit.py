import json
from pathlib import Path
D=json.loads(Path(__file__).with_name('patterns.json').read_text())['pattern']
def tape(xs,b):return hex(sum(x<<(b*i) for i,x in enumerate(xs)))
def masks(xs):return [sum(1<<j for j in p) for p in xs]
sides=D['sides']
head='''import WideSharedBlockAssembly
namespace RectangularH3.External.G29.FullPair1011

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

def readTape (d w i : Nat) : Nat := (d >>> (w*i)) % 2^w
'''
cols=masks(D['rawX']),masks(D['rawY'])
for t,data in zip(('x','y'),cols):
 head+=f'def {t}Tape : Nat := {tape(data,48)}\ndef {t}Mask (i : Fin 608) : Nat := readTape {t}Tape 48 i.val\n'
head+='''
def ownerCoordMask (side : Fin 2) : Nat := 511 <<< (9*side.val)
def retainedX (side : Fin 2) : Nat := (2^25-1)-ownerCoordMask side
def retainedY (side : Fin 2) : Nat := (2^47-1)-ownerCoordMask side

def ordinaryRead (side : Fin 2) (i : Fin 607) : Nat × Nat × Nat × Nat :=
  let d := if side=0 then ordinaryT0 else ordinaryT1
  let w := readTape d 32 i.val
  (w % 1024, (w >>> 10) % 1024, (w >>> 20) % 32, (w >>> 25) % 64)
'''
for k,z in enumerate(sides):
 vals=[r[0]+(r[1]<<10)+(q[0]<<20)+(q[1]<<25) for q,r,_ in z['ordinary']]
 head=head.replace('def ordinaryRead',f'def ordinaryT{k} : Nat := {tape(vals,32)}\n\ndef ordinaryRead')
head+='''
def work (side : Fin 2) (i : Fin 607) : Prop :=
  let (l,r,u,v) := ordinaryRead side i
  ∃ hL : l<608, ∃ hR : r<608, (xMask ⟨l,hL⟩ &&& retainedX side) = 2^u ∧
    (yMask ⟨r,hR⟩ &&& retainedY side) = 2^v

def workBool (side : Fin 2) (i : Fin 607) : Bool :=
  let (l,r,u,v) := ordinaryRead side i
  if hL : l<608 then
    if hR : r<608 then
      (xMask ⟨l,hL⟩ &&& retainedX side) == 2^u &&
      (yMask ⟨r,hR⟩ &&& retainedY side) == 2^v else false
  else false

theorem work_of_true (side : Fin 2) (i : Fin 607) (h : workBool side i = true) : work side i := by
  unfold workBool at h
  unfold work
  dsimp only at *
  split at h
  next hL =>
    split at h
    next hR =>
      exact ⟨hL,hR,of_decide_eq_true (by simpa [Bool.and_eq_true] using (Bool.and_eq_true.mp h).1),
        of_decide_eq_true (by simpa [Bool.and_eq_true] using (Bool.and_eq_true.mp h).2)⟩
    next => contradiction
  next => contradiction

private theorem ordinaryBool0 : ∀ i : Fin 607, workBool 0 i = true := by decide +kernel
private theorem ordinaryBool1 : ∀ i : Fin 607, workBool 1 i = true := by decide +kernel

theorem ordinarySupport0 (i : Fin 607) : work 0 i := work_of_true _ _ (ordinaryBool0 i)
theorem ordinarySupport1 (i : Fin 607) : work 1 i := work_of_true _ _ (ordinaryBool1 i)

/-- The shared labels are roles 23 and 24. Opposite-owner supports are
removed by retained masks. These four identities are literally on the
same X and Y tapes as the ordinary columns. -/
theorem sharedSupport :
    (xMask 23 &&& retainedX 0)=2^9 ∧ (yMask 23 &&& retainedY 0)=2^11 ∧
    (xMask 24 &&& retainedX 0)=2^10 ∧ (yMask 24 &&& retainedY 0)=2^12 ∧
    (xMask 23 &&& retainedX 1)=2^0 ∧ (yMask 23 &&& retainedY 1)=2^2 ∧
    (xMask 24 &&& retainedX 1)=2^1 ∧ (yMask 24 &&& retainedY 1)=2^3 := by
  decide +kernel

#print axioms ordinarySupport0
#print axioms ordinarySupport1
#print axioms sharedSupport
end RectangularH3.External.G29.FullPair1011
'''
head=head.replace('of_decide_eq_true (by simpa [Bool.and_eq_true] using (Bool.and_eq_true.mp h).1)','(beq_iff_eq.mp (Bool.and_eq_true.mp h).1)').replace('of_decide_eq_true (by simpa [Bool.and_eq_true] using (Bool.and_eq_true.mp h).2)','(beq_iff_eq.mp (Bool.and_eq_true.mp h).2)')
Path('/tmp/h3-conn/src/G29FullPair1011Support.lean').write_text(head)
