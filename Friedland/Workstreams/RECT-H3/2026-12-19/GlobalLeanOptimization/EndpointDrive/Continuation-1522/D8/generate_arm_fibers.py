"""Provide one verified roster for every arm of each fixed coordinate candidate."""
import sys, hashlib
from pathlib import Path
import numpy as np
p=Path(__file__).resolve().parent
name=sys.argv[1]
assert name in ("BAND","D8")
src=p.parent.parent/'h3-publish-1445/CoordinateCandidate'/f'{name}-coordinate-seed1.npz'
pins={'BAND':'818247ae39623db5ccd19bcae0eea89db02f68d39104bcd451c330580cdc58cd',
      'D8':'4b9a56f970f9107ad605e79feab3933048bd2b1b6452368afbda6bc62503d839'}
assert hashlib.sha256(src.read_bytes()).hexdigest()==pins[name]
z=np.load(src,allow_pickle=False); W=z['W']; a=z['mark_x'].shape[1];b=z['mark_y'].shape[1]; n=len(W)
def arr(ls):
    return '#['+','.join('['+','.join(map(str,l))+']' for l in ls)+']'
asupp=[[k for k,(i,j) in enumerate(W) if i==x] for x in range(a)]
bsupp=[[k for k,(i,j) in enumerate(W) if j==y] for y in range(b)]
isband=name=='BAND'
ns='BandCoordinate1458' if isband else 'D8Coordinate1522'
im='BandCoordinateRoster1458' if isband else 'D8CoordRoster1522'
pref='Band' if isband else 'D8'
s=f'''import GaleArmFibers1522
import {im}
namespace RectangularH3.{pref}Fibers1522
open RectangularH3.{ns} RectangularH3.Gale
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private def ix : Array (List (Fin {n})) := {arr(asupp)}
private def iy : Array (List (Fin {n})) := {arr(bsupp)}
def xr (i : Fin {a}) : List (Fin {n}) := ix[i.val]!
def yr (i : Fin {b}) : List (Fin {n}) := iy[i.val]!
theorem xr_nodup : ∀ i, (xr i).Nodup := by decide +kernel
theorem yr_nodup : ∀ i, (yr i).Nodup := by decide +kernel
private theorem xm : ∀ (i : Fin {a}) (w : Fin {n}), w ∈ xr i ↔ (cell w).2 = i := by
  decide +kernel
private theorem ym : ∀ (i : Fin {b}) (w : Fin {n}), w ∈ yr i ↔ (cell w).1 = i := by
  decide +kernel
theorem xr_exact (i : Fin {a}) : (xr i).toFinset = supportRowFiber1522 e i := by
  ext w
  simp [supportRowFiber1522, retained_cell1458, xm]
theorem yr_exact (i : Fin {b}) : (yr i).toFinset = supportColFiber1522 e i := by
  ext w
  simp [supportColFiber1522, retained_cell1458, ym]
#print axioms xr_exact
#print axioms yr_exact
end RectangularH3.{pref}Fibers1522
'''
(p/f'{pref}ArmFibers1522.lean').write_text(s)
