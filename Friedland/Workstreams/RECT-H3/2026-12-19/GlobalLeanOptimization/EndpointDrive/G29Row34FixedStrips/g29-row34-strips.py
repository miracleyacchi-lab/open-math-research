import numpy as np
from pathlib import Path
import sys
o=Path('/tmp/h3-conn/src')
arr=np.load('/tmp/h3-g29-integration/leading-masked/bank0.npz');N=1103
L=np.eye(N,dtype=np.int64);L[np.tril_indices(N,-1)]=arr['lower']
U=np.diag(arr['diagonal'].astype(np.int64));U[np.triu_indices(N,1)]=arr['upper']
def enc(a): return hex(sum(int(v)<<(10*k) for k,v in enumerate(a)))
def vec(a):return '#['+','.join(map(str,a))+']'
s=1;nums=[]
for _ in range(36):
 r=[]
 for _ in range(72):s=s*48271%2147483647;r.append(s%1009)
 nums.append(r)
def coef(u,v):return (nums[35][v]-nums[35][u]*pow(nums[0][u],-1,1009)*nums[0][v])%1009
for B,W in zip(map(int,sys.argv[1::2]),map(int,sys.argv[2::2])):
 p,q=divmod(B,46)
 assert q+W<=46 and B+W<=1103
 x=coef(0,p+1); y=np.array([coef(25,26+j) for j in range(q,q+W)])
 c=L[34,:35]@U[:35,B:B+W]+1009*1008-x*y
 assert not (c<0).any() and not (c%1009).any()
 c=c//1009
 mi=f'G29Row34Strip{B}N{W}';
 head='''namespace RectangularH3.External.G29
noncomputable section
open scoped BigOperators Matrix
open RectangularH3.Packet.G29Packed
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
'''
 (o/(mi+'Numeric.lean')).write_text('import G29FrozenRow34Bridge\n'+head+f'''
namespace R34B{B}N{W}
def ut (j : Fin {W}) : Nat :=
    (#[{','.join(enc(U[:,j]) for j in range(B,B+W))}] : Array Nat)[j.val]!
def x (_ : Fin 1) : Nat := {x}
def y (j : Fin {W}) : Nat := ({vec(y)} : Array Nat)[j.val]!
def corr (_ : Fin 1) (j : Fin {W}) : Nat := ({vec(c)} : Array Nat)[j.val]!

theorem bounds : ∀ j : Fin {W},
    (∑ k, row34L k * row34U ut k j) + 1009*1008 < 2^31 ∧
      x 0*y j+1009*corr 0 j < 2^31 := by decide +kernel
theorem packed :
    (∑ k, pack ((2^31:Nat)^{W}) (List.ofFn fun _ : Fin 1 => row34L k) *
      pack (2^31) (List.ofFn (row34U ut k))) +
      1009*packRows (2^31) (fun _ : Fin 1 => fun _ : Fin {W} => 1008) =
    pack ((2^31:Nat)^{W}) (List.ofFn x) * pack (2^31) (List.ofFn y) +
      1009*packRows (2^31) corr := by decide +kernel

#print axioms bounds
#print axioms packed
end R34B{B}N{W}
end
end RectangularH3.External.G29
''')
 (o/(mi+'Final.lean')).write_text('import '+mi+'Numeric\n'+head+f'''
namespace R34B{B}N{W}
def col (j : Fin {W}) : Fin 1103 := ⟨{B}+j.val,by omega⟩
private theorem readX : (crossXNat01 0 35)[{p}]! = x 0 := by decide +kernel
private theorem readY : ∀ j : Fin {W},
    (crossYNat01 0 35)[{q}+j.val]! = y j := by decide +kernel
private theorem readNat (j : Fin {W}) :
    leadingNatEntry01 0 34 (col j) = x 0*y j%1009 := by
  have h := row34_read_strip (p:={p}) (q:={q}) (by decide) (by decide) (by decide) j
  rw [readX, readY] at h
  exact h

theorem physical (j : Fin {W}) :
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc 34 (col j) =
      ∑ k, (row34FullL k : F01)*(row34FullU ut k j : F01) := by
  apply row34_frozen_of_prefix
  intro j
  have h := zmod_matrix_tile_of_padded_pack (B:=2^31) (p:=1009) (d:=1008) (by decide)
    (fun _ : Fin 1 => row34L) (row34U ut) x y corr
    (fun _ j => (bounds j).1)
    (fun i j => by have hi : i=0 := Subsingleton.elim _ _; subst i; exact (bounds j).2)
    packed 0 j
  rw [readNat, ZMod.natCast_mod, Nat.cast_mul]
  exact h.symm
#print axioms physical
end R34B{B}N{W}
end
end RectangularH3.External.G29
''')
