"""Generate the one bounded Lean inverse-row benchmark from the pinned H."""
import runpy
from pathlib import Path
import numpy as np
D=runpy.run_path(str(Path(__file__).with_name('check_same_band_m2.py')))
p,H,Q=D['p'],D['H'],D['Q']; reduce_mat=D['reduce_mat']
T=H[:3].transpose(1,0,2).reshape(34,30)
sel=D['selrows'][0]
out,piv=reduce_mat(np.column_stack([T[sel], np.eye(30,dtype='int64')]))
assert out[:,:30].tolist()==np.eye(30,dtype='int64').tolist()
li=np.zeros(34,dtype='int64'); li[sel]=out[29,30:]
assert (li@T%p==np.eye(30,dtype='int64')[29]).all()
w=sum(int(x)<<(10*k) for k,x in enumerate(li))
s='''import BandMixedData1522
import RectangularH3.LinearAlgebra  -- IMPORT_PLACEHOLDER

namespace RectangularH3.SmallDeficit
open RectangularH3.BandCoordinate.Mixed1522 Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def m2Private0Physical2258 (i : Fin 34) (j : Fin 30) : ZMod 1009 :=
  H (.inl ⟨j.val/10, by have := j.isLt; omega⟩) i ⟨j.val%10, Nat.mod_lt _ (by decide)⟩
def m2Private0Left29_2258 (i : Fin 34) : ZMod 1009 :=
  (readWord WORD 10 i.val : Nat)

theorem m2_private0_last_row2258 (j : Fin 30) :
    (∑ i : Fin 34, m2Private0Left29_2258 i * m2Private0Physical2258 i j)
    = if j=29 then 1 else 0 := by
  revert j
  decide +kernel

#print axioms m2_private0_last_row2258
end RectangularH3.SmallDeficit
'''.replace('WORD',hex(w)).replace('import RectangularH3.LinearAlgebra  -- IMPORT_PLACEHOLDER\n','')
Path(__file__).with_name('BandSameHPrivateProbe2258.lean').write_text(s)
