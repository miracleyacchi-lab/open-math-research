"""Audit closed subtrees: recompute exact bounds; independently enumerate children."""
from pathlib import Path
from itertools import combinations
from math import prod
import json
HERE=Path(__file__).resolve().parent
# Load precisely the previous calculation's definitions; no search is run.
source=(HERE/'owner_chain.py').read_text().split('upper=bound(B,front,rows,J')[0]
import sys
sys.argv=[str(HERE/'owner_chain.py'),str(HERE/'prior_result.json')]
exec(compile(source,str(HERE/'owner_chain.py'),'exec'))
D=json.loads((HERE/'deep_result.json').read_text())

def independently_enumerate(FS,lo,hi):
    # Product of all ordinary children must divide p+1, with no repetition.
    # Enumerate subset cardinalities rather than recursion on the old rows.
    fs=sorted(FS); out=set()
    for k in range(len(fs)+1):
        if 2*prod(fs[:k])>hi+1:break
        for Q in combinations(fs,k):
            d=prod(Q)
            if 2*d>hi+1:continue
            for u in range(1,hi.bit_length()+1):
                v=0
                while (x:=d*2**u*5**v)<=hi+1:
                    p=x-1
                    if (u+v)%2 and lo<p<=hi and prime(p):out.add(p)
                    v+=1
    return out

def reconstruct(path):
    S1=S|set(path); fs=set(S1); fs.remove(3); aa=0;ee=1
    for p in sorted(S1):
        assert prime(p) and (p==3 or p%3==1)
        for q,v in factors(p+1).items():
            if q==2:aa+=v
            elif q==5:ee+=v
            else:
                assert q in fs and v==1
                fs.remove(q)
    bb=prod(F(p+1,p) for p in S1)
    R=list(rows)
    for s in path:
        assert 2*s*min(front)>M+1
        for m,u,v in smooth:
            p=m*s-1
            if p>M:break
            if prime(p):R.append((p,u,v,(s,)))
    return bb,fs,aa,ee,R

counts={'roots':0,'nodes':0,'internal':0,'leaves':0,'children':0}
def audit(node):
    counts['nodes']+=1
    path=node['path'];bb,fs,aa,ee,R=reconstruct(path)
    assert bb<2
    N=max(path[-1],int(bb/(2-bb)))
    assert N==node['N']
    if node['status']=='bound':
        U=bound(bb,fs,R,N,aa,ee)
        assert U==F(node['upper']) and U<2
        counts['leaves']+=1;return
    assert node['status']=='closed'
    hi=node['cutoff'];U=bound(bb,fs,R,hi,aa,ee)
    assert U==F(node['cutoff_upper']) and U<2
    expected=independently_enumerate(fs,N,hi)
    got={c['path'][-1] for c in node['children']}
    assert expected==got and len(got)==len(node['children'])
    counts['internal']+=1;counts['children']+=len(got)
    for c in node['children']:
        assert c['path'][:-1]==path
        audit(c)
for root in D['roots']:
    if root['status']=='closed':
        audit(root);counts['roots']+=1
assert counts['roots']==3
print(json.dumps(counts,sort_keys=True))
print('CLOSED_SUBTREES_EXACT_BOUND_AND_CHILD_COVERAGE_ACCEPTED')
