from pathlib import Path
import numpy as np, sys
d=Path(__file__).resolve().parent
x=np.load(d/'BAND-large-donor-eliminated.npz')
U=x['I'][0]; M=x['M']
Y=U@M
assert list(Y%1009)==[1]+[0]*119
Q=Y//1009
assert max(Q)<2**17
def pack(a,n): return hex(sum(int(x)<<(i*n) for i,x in enumerate(a)))
s=(d/'BandMixedFirstInverse1522.template').read_text()
(d/'BandMixedFirstInverse1522.lean').write_text(s.replace('@U@',pack(U,10)).replace('@Q@',pack(Q,17)))
