from pathlib import Path
import numpy as np
d=Path(__file__).resolve().parent
a=np.load('h3-publish-1445/CoordinateCandidate/BAND-coordinate-seed1.npz')
x=np.load(d/'BAND-large-donor-eliminated.npz')
def packed(m,n=10): return hex(sum(int(v)<<(i*n) for i,v in enumerate(m.flatten())))
L,H=a['L'],a['local_H']
picks,rest=x['picks'],x['rest']
s=(d/'BandMixedData1522.template').read_text()
(d/'BandMixedData1522.lean').write_text(s.replace('@L@',packed(L)).replace('@H@',packed(H)).replace('@P@',packed(picks,6)).replace('@R@',packed(rest,6)))
