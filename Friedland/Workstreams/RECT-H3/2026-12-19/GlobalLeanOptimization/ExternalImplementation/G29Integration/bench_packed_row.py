"""Emit one exact 32-coordinate packed PLU equality as a Lean pilot."""
import sys, json, importlib.util
from pathlib import Path
import numpy as np
p=Path(sys.argv[1])
s=importlib.util.spec_from_file_location('g29',p/'g29_25_47_75.py')
g=importlib.util.module_from_spec(s);s.loader.exec_module(g)
js=json.loads((p/'g29_25_47_75_light.json').read_text())
rows=g.rows((0,1)); A,_=g.mat(rows,(0,1),*g.values(1))
ids=[i for i,w in enumerate(rows) if i in set(js['blocks']['0,1']['cols']) and w[2]==(1,)]
n=1103; P=A[ids,1104:1104+n].copy(); U=P.copy(); I=np.eye(n,dtype=np.int64)
row=1102; L=np.zeros(n,dtype=np.int64);L[row]=1
for j in range(n):
 assert U[j,j]
 f=U[j+1:,j]*pow(int(U[j,j]),-1,1009)%1009
 if j<row:L[j]=f[row-j-1]
 U[j+1:,j:]=(U[j+1:,j:]-f[:,None]*U[j:j+1,j:])%1009
# Near right end, almost all of 1,103 summands are active.
a,b=1071,1103
uv=U[:,a:b]
sums=L@uv
assert int(max(sums)) <= n*1008**2 < 2**31
assert np.array_equal(sums%1009,P[row,a:b])
def packed(seq):return sum(int(x)<<(31*i) for i,x in enumerate(seq))
rem=packed(sums//1009)
pv=packed(P[row,a:b]);assert pv+1009*rem==sum(int(x)*packed(r) for x,r in zip(L,uv))
pairs=',\n  '.join(f'({int(x)}, 0x{packed(r):x})' for x,r in zip(L,uv))
print('''import Mathlib.Data.Nat.Basic
namespace RectangularH3.External.G29
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
def pilotTerms : List (Nat × Nat) := [
  '''+pairs+''']
theorem rightmostPackedPilot :
    pilotTerms.foldl (fun acc pair => acc + pair.1 * pair.2) 0 =
    '''+f'0x{pv:x} + 1009 * 0x{rem:x}'+''' := by
  decide +kernel
#print axioms rightmostPackedPilot
end RectangularH3.External.G29''')
