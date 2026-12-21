"""Emit the first four BAND rows of the actual restricted pair normalization."""
from pathlib import Path
import sys, numpy as np
from trial import rref
here=Path(__file__).resolve().parent
f=np.load(here/'BAND-coordinate-seed1.npz')
X,Y,W,A,N,J,F=(f[k].astype(np.int64) for k in ('mark_x','mark_y','W','pair','pair_N','pair_pivots','pair_free'))
I=np.eye(17,dtype=np.int64)
L,K=rref(np.hstack([A[:,J],I]),cols=17)
assert np.array_equal(L[:,:17],I)
U=L[:,17:];M=U@A%1009
assert np.array_equal(M[:,J],I) and np.array_equal(M[:,F],-N[J]%1009)
def arr(a):
    if np.ndim(a)==0:return str(int(a))
    return '#['+','.join(arr(v) for v in a)+']'
lo,hi=map(int,sys.argv[1:]);j=hi-lo
raw='''import D8GaleFactored1422
namespace RectangularH3.BandCoordinate1458
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
'''
for n,a,ty in [('xs',X,'Array (Array Nat)'),('ys',Y,'Array (Array Nat)'),('ci',W[:,0],'Array Nat'),('cj',W[:,1],'Array Nat'),('ut',U,'Array (Array Nat)'),('ht',M,'Array (Array Nat)')]:
    raw+=f'def {n} : {ty} := {arr(a)}\n'
raw+='''def cell (w : Fin 51) : Fin 13 × Fin 13 :=
  (⟨cj[w.val]! % 13, Nat.mod_lt _ (by decide)⟩,
   ⟨ci[w.val]! % 13, Nat.mod_lt _ (by decide)⟩)
def x (i : Fin 17) (a : Fin 13) : Nat := (xs[i.val]!)[a.val]!
def y (i : Fin 17) (b : Fin 13) : Nat := (ys[i.val]!)[b.val]!
def physicalNat (i : Fin 17) (w : Fin 51) : Nat := y i (cell w).1 * x i (cell w).2
def physical (i : Fin 17) (w : Fin 51) : ZMod 1009 :=
  (y i (cell w).1 : ZMod 1009) * (x i (cell w).2 : ZMod 1009)
def u (i j : Fin 17) : Nat := (ut[i.val]!)[j.val]!
def rhs (i : Fin 17) (w : Fin 51) : Nat := (ht[i.val]!)[w.val]!
end RectangularH3.BandCoordinate1458
'''
(here/'BandCoordinateData1458.lean').write_text(raw)
t=f'''import BandCoordinateData1458
namespace RectangularH3.BandCoordinate1458
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def row{lo} (i : Fin {j}) : Fin 17 := ⟨{lo}+i.val, by omega⟩
private theorem cells{lo} : ∀ (i : Fin {j}) (w : Fin 51),
    (∑ k : Fin 17, u (row{lo} i) k * physicalNat k w) % 1009 = rhs (row{lo} i) w := by
  decide +kernel
theorem physical_normalization{lo}_1458 (i : Fin {j}) (w : Fin 51) :
    (∑ k : Fin 17, (u (row{lo} i) k : ZMod 1009) * physical k w) = (rhs (row{lo} i) w : ZMod 1009) := by
  have h := congrArg (Nat.cast : Nat → ZMod 1009) (cells{lo} i w)
  rw [ZMod.natCast_mod] at h
  simpa [physicalNat, physical, Nat.cast_sum, Nat.cast_mul] using h
#print axioms physical_normalization{lo}_1458
end RectangularH3.BandCoordinate1458
'''
(here/f'BandCoordinateNorm{lo}to{hi}1458.lean').write_text(t)
