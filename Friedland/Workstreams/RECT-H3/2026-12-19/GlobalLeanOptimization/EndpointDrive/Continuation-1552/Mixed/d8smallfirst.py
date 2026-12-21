import re,numpy as np
from pathlib import Path
d=Path(__file__).resolve().parent
p=d.parent.parent/'h3-publish-1522/Mixed'
s=(p/'BandMixedFoldedData1522.lean').read_text()
x=np.load(p/'D8-small-donor-eliminated.npz')
a=np.load(d.parent.parent/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')
U=x['I'][0].reshape(2,49); H=a['local_H'][:14]; L=a['L2']; pi=x['picks']; eta=x['rest']
V=np.array([(-U[j]@H[j,eta[j]])%1009 for j in range(2)])
Q=[]
for t in range(12):
 w=L[:,2+t]; mass=sum((w[j]*U[j]%1009)@H[2+t,eta[j]]+(w[j]*V[j]%1009)@H[2+t,pi[j]] for j in range(2))
 assert list(mass%1009)==[int(t==k==0) for k in range(8)]
 Q.extend(mass//1009)
assert max(Q)<2**18
def pack(a,n):return hex(sum(int(v)<<(i*n) for i,v in enumerate(a)))
for name,num in [('u',pack(U.flat,10)),('v',pack(V.flat,10)),('q',pack(Q,18))]:
 s=re.sub(rf'(def {name}Tape : Nat := )\S+',rf'\g<1>{num}',s)
s=s.replace('BandMixedData1522','D8SmallMixedData1552').replace('BandCoordinate.Mixed1522','D8Coordinate.Small1552')
s=s.replace('readWord','word').replace('24*i.1.val','49*i.1.val').replace('10*d.val','8*d.val').replace('10*t.val','8*t.val')
s=s.replace('170*(1008*1008)','114*(1008*1008)').replace('(Hnat_bound _ _ _)','(Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))')
s=s.replace('  change (∑ i : Idx, (aNat t i : ZMod 1009) * H (.inr t) (coordinate i) k) =\n    (target t k : ZMod 1009) at hp\n  exact hp','  simpa only [cast_Hnat] using hp')
(d/'D8SmallFoldedFirst1552.lean').write_text(s)
s=(p/'BandMixedFoldedEntry1522.lean').read_text().replace('BandMixedFoldedData1522','D8SmallFoldedFirst1552').replace('BandCoordinate.Mixed1522','D8Coordinate.Small1552')
s=s.replace('band_first_left_inverse_two_marks1522','d8_small_first_left_inverse_two_marks1552')
(d/'D8SmallFoldedEntry1552.lean').write_text(s)
