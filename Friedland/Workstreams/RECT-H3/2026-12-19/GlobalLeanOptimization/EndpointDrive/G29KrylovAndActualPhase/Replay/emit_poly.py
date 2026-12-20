"""Emit two exact base-2^40 congruences and their no-carry witness checks."""
import json,sys
from pathlib import Path
import numpy as np
D=json.loads(Path(sys.argv[1]).read_text())
p=1009
n=len(D['recipe'])
m=2*n
def vec(k): return np.array(D[k],dtype=np.int64)
def padded(a,n): return np.pad(a,(0,n-len(a)))
def enc(a): return hex(sum(int(x)<<(40*i) for i,x in enumerate(a)))
tmp=np.convolve(vec('Q'),vec('moments'))[:m]
r=padded(vec('P'),m)
assert np.all(tmp%p==r)
k=(tmp-r)//p
uq=np.convolve(vec('U'),vec('Q'))
vp=np.convolve(vec('V'),vec('P'))
l=max(len(uq),len(vp))
t=padded(uq,l)+padded(vp,l)
t[0]-=1
assert t.min()>=0 and np.all(t%p==0)
t=t//p
assert max(np.max(tmp),np.max(p*t+1)) < (1<<40)
parts=[f'def packed{s} : ℕ := {enc(vec(s))}' for s in ['P','Q','U','V','moments']]
parts += [f'def padeCarry : ℕ := {enc(k)}',f'def bezoutCarry : ℕ := {enc(t)}']
out='''import G29KrylovPackedPolynomial
namespace RectangularH3.Krylov.PolyPilot01
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000
'''+ '\n'.join(parts)+f'''
theorem pade_product01 :
    (packedQ*packedmoments) % (2^(40*{m})) = packedP+1009*padeCarry := by decide +kernel
theorem bezout_product01 :
    packedU*packedQ+packedV*packedP = 1+1009*bezoutCarry := by decide +kernel
#print axioms pade_product01
#print axioms bezout_product01
end RectangularH3.Krylov.PolyPilot01
'''
Path(sys.argv[2]).write_text(out)
