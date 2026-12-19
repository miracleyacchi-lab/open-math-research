"""Extract only the receipt entries touched by one geometry, without masks."""
from math import gcd
import json, pathlib, sys
D={tuple(key):(lo,hi,ws) for key,lo,hi,ws in json.load(open(sys.argv[1]))}
a,b,c=25,77,159
L=a+b-2; R=(a*b*c+L+c-1)//(L+c)
m,r=divmod(R,a)
d,k,e=2*m-b,b-m,c-2*m
H=int(2*r>=a)
A,B,Dc=m+d+1+H,b-1,k+e-2-H
N=A+B+Dc
C=-Dc*(2*r//a)+2*N*r//a
g=gcd(a,r)
def u(s):return A*((s-2*r)//a)+B*((s-r)//a)-(N*s//a)+C
def cfg(s):
 x=(s-2*r)//a-(s-3*r)//a
 return m+x,d+(s-r)//a-(s-3*r)//a,k+(s-r)//a,k-(s+r)//a
cuts=sorted({0,a,r,2*r%a,3*r%a,-r%a})
ends=[(l,h-g) for l,h in zip(cuts,cuts[1:])]
shift=(min(cfg(l)[0]*cfg(l)[1]-u(l) for l,h in ends)-min(u(h) for l,h in ends))//2
needed=set()
for l,h in ends:
 M,d0,K0,K1=cfg(l)
 for p in range(2):
    lo=u(h)+shift;hi=u(l)+shift;lo+=(p-lo)%2;hi-=(hi-p)%2
    if lo>hi:continue
    q=min(d0,M-d0-1);q-=int(q==d0-1 and p==1)
    f=int(min(K0,K1)<=d0);w=int(bool(f and K0<=d0))
    key=M,d0,q,f,w,p
    bounds=D[key]
    assert bounds[0]<=lo<=hi<=bounds[1]
    needed.add(key)
rows=[]
for ky in sorted(needed):
 lo,hi,ws=D[ky]
 inds=', '.join(f'({k},{j})' for _,_,k,j in ws)
 rows.append('  ⟨'+','.join(map(str,(*ky,lo,hi)))+', ['+inds+']⟩')
def v(x):return str(x) if x>=0 else '('+str(x)+')'
P=' '.join(map(v,[a,r,m,d,k,N,A,B,C,shift,g]))
params=' '.join(map(v,[a,r,N,A,B,C,shift]))
keys=' '.join(map(v,[a,r,m,d,k]))
s='''import CenteredEndpointCheck
import CenteredReceiptLookup
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 12000
def exampleRows : List IntervalReceipt := [
'''+',\n'.join(rows)+'''
]
theorem exampleRows_ok : exampleRows.all IntervalReceipt.accept=true := by decide +kernel
def exampleTable : ReceiptKey → Option IntervalReceipt := (lookupReceipt · exampleRows)
'''
s+=f'''theorem exampleEndpoints_ok : checkEndpoints {P} exampleTable=true := by decide +kernel
theorem example_all_residue_targets (s : ℤ) (hs : 0≤s ∧ s<{a}) (hsd : ({g}:ℤ)∣s) :
    let y := phaseTarget {params} s
    let key := rawKey {keys} s (y%2)
    ∃ rc, exampleTable key=some rc ∧ keyOf rc=key ∧ rc.packet.mass y :=
  phase_target_of_endpoint_check {P} s exampleTable (by decide) (by decide)
    (by decide) (by decide) hs hsd (by decide) (lookupReceipt_checked exampleRows exampleRows_ok)
    exampleEndpoints_ok

#print axioms example_all_residue_targets
end RectangularH3.Centered.ResidueGridAudit
'''
pathlib.Path(sys.argv[2]).write_text(s)
print('rows',len(rows),'cells',ends,'parameters',P)
