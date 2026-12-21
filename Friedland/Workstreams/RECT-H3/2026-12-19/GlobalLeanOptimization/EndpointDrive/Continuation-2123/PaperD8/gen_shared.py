from pathlib import Path
import json,numpy as np,re
o=Path(__file__).resolve().parent
d=json.loads((o/'Linked15GF1009.json').read_text())
H=np.load(o.parents[1]/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')['local_H']
Q=np.array(d['quotient']);L=np.array([a['annihilator'] for a in d['per_alternative']])
T=L@Q;T0=T%1009;A=T0@H[0]
assert np.array_equal(A%1009,np.array(d['shared_functionals']))
def lit(a):return '#['+','.join(lit(v) if isinstance(v,(np.ndarray,list)) else str(v) for v in a)+']'
tables=[(s,m) for s,m in [('ltab',L),('rtab',T0),('qtab0',T//1009),('stab',A%1009),('qtab1',A//1009),('invtab',d['shared_functionals_inverse'])]]
s='''import D8LinkedCoreRow02018

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def beta2123 : Nat := 67108864

'''
for n,m in tables:s+=f'def {n}2123 : Array (Array Nat) := {lit(m)}\n'
s+='''def natEntry2123 {m n : Nat} (A : Array (Array Nat)) (bound : Nat)
    (i : Fin m) (j : Fin n) : Nat := (A[i.val]!)[j.val]! % bound
def linkedL2123 : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (natEntry2123 ltab2123 1009 i j : ZMod 1009)
def sharedMat2123 : Matrix (Fin 8) (Fin 8) LField1920 :=
  fun i j => (natEntry2123 stab2123 1009 i j : ZMod 1009)
def sharedInv2123 : Matrix (Fin 8) (Fin 8) LField1920 :=
  fun i j => (natEntry2123 invtab2123 1009 i j : ZMod 1009)
'''
p=(o.parents[1]/'h3-publish-1920/PaperD8/Linked15SharedRow0_1920.lean').read_text()
s+=p[p.index('private theorem beta_sound'):p.index('theorem linked_ell_Q0_actual1920')].replace('beta','beta2123')
s+='''private theorem ell_Q_rest (i : Fin 7) (k : Fin 57) :
    (∑ j : Fin 9, (natEntry2123 ltab2123 1009 i.succ j : ZMod 1009) *
      (linkedQNat1920 j k : ZMod 1009)) = (natEntry2123 rtab2123 1009 i.succ k : ZMod 1009) := by
  exact beta2123_sound (m:=9) (n:=57) (by decide)
    (natEntry2123 ltab2123 1009 i.succ) linkedQNat1920
    (natEntry2123 rtab2123 1009 i.succ) (natEntry2123 qtab02123 65536 i.succ)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))
    (by fin_cases i <;> decide +kernel) k

private theorem shared_rest (i : Fin 7) (k : Fin 8) :
    (∑ j : Fin 57, (natEntry2123 rtab2123 1009 i.succ j : ZMod 1009) *
      (hnat 0 j k : ZMod 1009)) = (natEntry2123 stab2123 1009 i.succ k : ZMod 1009) := by
  exact beta2123_sound (m:=57) (n:=8) (by decide)
    (natEntry2123 rtab2123 1009 i.succ) (hnat 0)
    (natEntry2123 stab2123 1009 i.succ) (natEntry2123 qtab12123 65536 i.succ)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))
    (by fin_cases i <;> decide +kernel) k

theorem linked_shared_actual2123 :
    linkedL2123 * (linkedQ2018 * sharedH 0) = sharedMat2123 := by
  rw [← Matrix.mul_assoc]
  ext i k
  refine Fin.cases ?_ (fun r => ?_) i
  · have hL (j : Fin 9) : natEntry2123 ltab2123 1009 (0 : Fin 8) j = linkedL0Nat1920 j := by
      fin_cases j <;> decide +kernel
    have hS (j : Fin 8) : natEntry2123 stab2123 1009 (0 : Fin 8) j = linkedS0Nat1920 j := by
      fin_cases j <;> decide +kernel
    simpa only [Matrix.mul_apply, linkedL2123, linkedQ2018, sharedMat2123, hL, hS]
      using linked_shared_row0_actual1920 k
  · simpa only [Matrix.mul_apply, linkedL2123, linkedQ2018, sharedMat2123, sharedH, ell_Q_rest]
      using shared_rest r k

theorem linked_shared_injective2123 :
    Function.Injective (linkedL2123 * (linkedQ2018 * sharedH 0)).mulVec := by
  rw [linked_shared_actual2123]
  have key : sharedInv2123 * sharedMat2123 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg sharedInv2123.mulVec h
  simpa only [Matrix.mulVec_mulVec, key, Matrix.one_mulVec] using h'

#print axioms linked_shared_actual2123
#print axioms linked_shared_injective2123
end RectangularH3.D8Arm1552
'''
(o/'D8LinkedShared2123.lean').write_text(s)
