from pathlib import Path
import numpy as np
d=Path(__file__).resolve().parent
x=np.load(d/'BAND-large-donor-eliminated.npz')
a=np.load('h3-publish-1445/CoordinateCandidate/BAND-coordinate-seed1.npz')
U=x['I'][0].reshape(5,24); H=a['local_H']; L=a['L']; pi=x['picks']; eta=x['rest']
V=np.array([(-U[j]@H[j,eta[j]])%1009 for j in range(5)])
Q=[]
for t in range(12):
 w=L[:,5+t]
 mass=np.zeros(10,dtype=np.int64)
 for j in range(5):mass+=(w[j]*U[j]%1009)@H[5+t,eta[j]]+(w[j]*V[j]%1009)@H[5+t,pi[j]]
 assert list(mass%1009)==[int(t==k==0) for k in range(10)]
 Q.extend(mass//1009)
assert max(Q)<2**18
def pack(a,n): return hex(sum(int(x)<<(i*n) for i,x in enumerate(a)))
s=(d/'BandMixedFolded1522.template').read_text()
(d/'BandMixedFolded1522.lean').write_text(s.replace('@U@',pack(U.flatten(),10)).replace('@V@',pack(V.flatten(),10)).replace('@Q@',pack(Q,18)))
