#!/usr/bin/env python3
"""Version2 kernel proof: use packed Nat rectangle and literal cast checks.
Immutable failed version1 retained. No repeated big ZMod decide."""
from pathlib import Path
import numpy as np,hashlib
R=Path(__file__).resolve().parent
q=R/'v24_last3_fixed_inverse.npz'
assert hashlib.sha256(q.read_bytes()).hexdigest()=="ad9d7a7d05f9bcc7f1000550c9180b23724ec00be5ec95d22085779ce61966e7"
data=np.load(q);x=data['02_xs'].astype(np.int64);y=data['02_ys'].astype(np.int64);J=data['02_J'].astype(np.int64)
A0=np.column_stack([x[:,i]*y[:,j]for i in range(6,25)for j in range(1,4)])
D=J@A0
assert A0.shape==(71,57) and D.shape==(14,57) and not np.any(D%1009)
B=1<<40
assert int(D.max())<B and 71*1023*(1023**2)<B
def pack(row):return sum(int(x)<<(40*i) for i,x in enumerate(row))
def arr(name, vals):return 'def '+name+' : Array Nat := #[\n  '+',\n  '.join(hex(v)for v in vals)+'\n]\n'
s=(R/'FBPair02Kernel.lean').read_text()
s=s.replace('namespace RectangularH3.FBOriginalV24.FBPair02Kernel','namespace RectangularH3.FBOriginalV24.FBPair02KernelV2').replace('end RectangularH3.FBOriginalV24.FBPair02Kernel','end RectangularH3.FBOriginalV24.FBPair02KernelV2')
s='import FBRadixRect\n'+s
start=s.index('theorem annAEntries')
end=s.index('theorem annA :',start)
s=s[:start]+arr('PA0',[pack(row)for row in A0])+arr('PD0',[pack(row)for row in D])+f'''
def PB0 (l : Fin 71) : Nat := PA0[l.val]!
def PD00 (d : Fin 14) : Nat := PD0[d.val]!
def A0Nat (l : Fin 71) (u : Fin 57) : Nat := X l (freeI u) * Y l (freeJ u)
def BTNat (i : Fin 25) (l : Fin 20) : Nat := RX l i * RY l 0

theorem fullDigit : ∀ l u, radixDigit {B} (PB0 l) u = A0Nat l u := by decide +kernel
theorem capJ (i : Fin 14) (j : Fin 71) : J i j ≤ 1023 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1024))
theorem capA0 (l : Fin 71) (u : Fin 57) : radixDigit {B} (PB0 l) u ≤ 1046529 := by
  rw [fullDigit]
  unfold A0Nat
  exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1024)))
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1024)))
theorem packB0 : ∀ l : Fin 71, PB0 l < {B}^57 := by decide +kernel
theorem packD0 : ∀ d : Fin 14, PD00 d < {B}^57 := by decide +kernel
theorem test0 : ∀ d : Fin 14, (∑ l : Fin 71, J d l * PB0 l) = PD00 d := by decide +kernel
theorem zero0 : ∀ d : Fin 14, ∀ u : Fin 57, radixDigit {B} (PD00 d) u % 1009 = 0 := by decide +kernel

theorem annANat (d : Fin 14) (u : Fin 57) :
    (∑ l : Fin 71, J d l * A0Nat l u) % 1009 = 0 := by
  have h := radix_rect_zero (p:=1009) {B} 1023 1046529 J PB0 PD00
    (by decide +kernel) (by decide +kernel) capJ capA0 packB0 packD0 test0 zero0 d u
  simpa only [fullDigit] using h

theorem annBNat : ∀ g l, (∑ i : Fin 25, F g i * BTNat i l)%1009=0 := by decide +kernel

theorem castModulo (x : Nat) : ((x % 1009 : Nat) : K) = (x : K) := by
  simp

theorem annAEntries (d : Fin 14) (u : Fin 57) : (∑ l : Fin 71, JJ d l * A0 l u)=0 := by
  have h := congrArg (fun v : Nat => (v : K)) (annANat d u)
  rw [castModulo] at h
  simpa only [JJ,A0,A0Nat,Nat.cast_sum,Nat.cast_mul,Nat.cast_zero] using h

theorem annBEntries (g : Fin 5) (l : Fin 20) : (∑ i : Fin 25, FF g i * BT i l)=0 := by
  have h := congrArg (fun v : Nat => (v : K)) (annBNat g l)
  rw [castModulo] at h
  simpa only [FF,BT,BTNat,Nat.cast_sum,Nat.cast_mul,Nat.cast_zero] using h
'''+s[end:]
start=s.index('theorem pivotAEntries');end=s.index('theorem pivotA :',start)
s=s[:start]+'''
theorem pivotANat : ∀ i j : Fin 57, A0Nat (pA i) j % 1009 = FBPivotA02.A i j := by decide +kernel
theorem pivotBNat : ∀ i j : Fin 20, BTNat (pB i) j % 1009 = FBPivotB02.A i j := by decide +kernel
theorem pivotAEntries (i j : Fin 57) : A0 (pA i) j = natZMatrix 1009 FBPivotA02.A i j := by
  have h := congrArg (fun v : Nat => (v : K)) (pivotANat i j)
  rw [castModulo] at h
  simpa only [A0,A0Nat,natZMatrix,Nat.cast_mul] using h
theorem pivotBEntries (i j : Fin 20) : BT (pB i) j = natZMatrix 1009 FBPivotB02.A i j := by
  have h := congrArg (fun v : Nat => (v : K)) (pivotBNat i j)
  rw [castModulo] at h
  simpa only [BT,BTNat,natZMatrix,Nat.cast_mul] using h
'''+s[end:]
out=R/'FBPair02KernelV2.lean';out.write_text(s);print(out.name,len(s),hashlib.sha256(s.encode()).hexdigest())
