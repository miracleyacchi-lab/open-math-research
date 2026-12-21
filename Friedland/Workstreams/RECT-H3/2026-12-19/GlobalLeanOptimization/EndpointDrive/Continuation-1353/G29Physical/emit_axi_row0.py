from pathlib import Path
import time,json,hashlib
import numpy as np
T=time.monotonic()
p=Path('h3-g29-rehydrate/arithmetic-input/split_6_7_0.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=="cc480f8f81b67e916a5a9defb2891945dc27bb535e1a31a94c6e4a84af12dbd5"
j=json.loads(p.read_text()); n=j['n']; m=8
A=np.zeros((n,n),dtype=np.int64)
for i,row in enumerate(j['rows']):
 for k,v in row:A[i,k]=v
U=np.concatenate([A,np.eye(n,m,dtype=np.int64)],axis=1)
for i in range(n):
 r=i+int(np.nonzero(U[i:,i])[0][0]); U[[i,r]]=U[[r,i]]
 U[i,i:]=(U[i,i:]*pow(int(U[i,i]),-1,1009))%1009
 for r in range(i+1,n):
  c=U[r,i]
  if c:U[r,i:]=(U[r,i:]-c*U[i,i:])%1009
X=np.zeros((n,m),dtype=np.int64)
for i in reversed(range(n)):X[i,:]=(U[i,n:]-U[i,i+1:n]@X[i+1:,:])%1009
d=np.eye(n,m,dtype=np.int64)
assert np.array_equal((A@X)%1009,d)
c=((A@X-d)//1009)[0,:]
pack=lambda v: hex(sum(int(x)<<(10*i) for i,x in enumerate(v)))
tape=pack(X.flatten()); carry=hex(sum(int(x)<<(22*i) for i,x in enumerate(c)))
assert max(c)< 2**22
anchor=Path('h3-g29-residual-input-manifests-1104/anchor-source/G29TemporalBatch670A0.lean')
import re
w=int(re.search(r'def rowTape : Nat := (0x[0-9a-f]+)',anchor.read_text())[1],16)%(1<<352)
expected=sum((k+4096*v)<<(22*i) for i,(k,v) in enumerate(j['rows'][0])); assert expected==w
print('carry max', int(max(c)), 'generation wall seconds',time.monotonic()-T,'n',n,'columns',m,'numeric input sha',hashlib.sha256(p.read_bytes()).hexdigest())
src=Path('h3-publish-1353/G29Physical/src/G29Small67AXIRow0Pilot1353.lean')
src.write_text('''import G29Small67PhysicalRow0Pilot1353

namespace RectangularH3.External.G29.Small67.Bank0
open Matrix RectangularH3.Krylov
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
def tileCandidate1353 : Nat := TAPE
def carryRow01353 : Nat := CARRY
def readTileEntry1353 (t : Fin 8) (j : Nat) : Nat :=
  tileCandidate1353 >>> (10*(8*j+t.val)) % 2^10
def readTileCarry1353 (t : Fin 8) : Nat :=
  carryRow01353 >>> (10*t.val) % 2^10
def tileRight1353 : Matrix (Fin remain) (Fin 8) (ZMod 1009) :=
  Matrix.of (fun j t => (readTileEntry1353 t j.val : ZMod 1009))
theorem tile_checked_sparse_row01353 (t : Fin 8) :
    rowMass22 (readTileEntry1353 t) 16 ROW =
      (if t = 0 then 1 else 0) + 1009 * readTileCarry1353 t := by
  revert t
  decide +kernel
theorem exactScaled_times_tile_row01353 (t : Fin 8) :
    (exactScaled * tileRight1353) 0 t = if t = 0 then 1 else 0 := by
  have hn := tile_checked_sparse_row01353 t
  rw [← bank0_phys_packed_row0_1353.2, actual_mass _ _ bank0_phys_packed_row0_1353.1] at hn
  have hz := congrArg (fun n : Nat => (n : ZMod 1009)) hn
  rw [← exactScaled_eq, Matrix.mul_apply]
  dsimp [tileRight1353]
  have h1009 : (1009 : ZMod 1009) = 0 := by decide
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, h1009, zero_mul, add_zero] using hz

#print axioms exactScaled_times_tile_row01353
end
end RectangularH3.External.G29.Small67.Bank0
'''.replace('TAPE',tape).replace('CARRY',carry).replace('ROW',hex(w)).replace('tileCandidate1353 >>> (10*(8*j+t.val)) % 2^10','(tileCandidate1353 >>> (10*(8*j+t.val))) % 2^10').replace('carryRow01353 >>> (10*t.val) % 2^10','(carryRow01353 >>> (22*t.val)) % 2^22'))
