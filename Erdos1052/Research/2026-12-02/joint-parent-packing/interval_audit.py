"""Exact two-sided compatible prefix test; upper bound includes every prime beyond C.
This is a relaxation, not a test for existence of an H2 solution.
"""
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from pathlib import Path
from contextlib import redirect_stdout
import runpy,sys,io,json,time
prior=Path(sys.argv[1]).resolve()
with redirect_stdout(io.StringIO()):r=runpy.run_path(str(prior))
B,C=r['B'],r['C'];fixed=r['fixed'];clhigh=r['clhigh'];children=r['children'];survive=r['survive'];L=len(r['leaves']);H=len(r['leaf_id'])-L;allh=(1<<H)-1
entries={};high_nodes={};value={}
for p in clhigh:
    ch=children(p+1)
    entries[p]=frozenset([p]) if p<=B else frozenset().union(*(entries[q] for q in ch))
    high_nodes[p]=frozenset() if p<=B else frozenset([p]).union(*(high_nodes[q] for q in ch))
    value[p]=prod((F(q+1,q) for q in high_nodes[p]),start=F(1))
S=r['S']-sum((F(2,p+1) for p in r['leafhigh'] if p<=C),F(0));W=F(C+2,C);beta=r['beta_cap'];target=r['target'];tail=beta/(1-S)
assert 0<S<r['S']
hopts=[(m>>L,value[p],p) for p,m in clhigh.items() if not entries[p]]
hlists=[sorted([(m,v,p) for m,v,p in hopts if m>>i&1],key=lambda x:x[1],reverse=True) for i in range(H)]
@lru_cache(None)
def highcap(m):
    if not m:return F(1)
    b=m&-m;i=b.bit_length()-1
    return max([highcap(m^b)]+[v*W*highcap(m^s) for s,v,p in hlists[i] if s&m==s])

def solve(ps,f,beta_factor):
    ids={p:1<<i for i,p in enumerate(ps)};alllow=(1<<len(ps))-1
    choices=[]
    for p,m in clhigh.items():
        es=entries[p]
        if not es or not es<=ids.keys():continue
        lm=sum(ids[q] for q in es);hm=m>>L
        choices.append((lm,hm,value[p],p))
    lists=[sorted([z for z in choices if z[0]>>i&1],key=lambda x:x[2],reverse=True) for i in range(len(ps))]
    @lru_cache(None)
    def cap(lm,hm):
        if not lm:return highcap(hm)
        i=(lm&-lm).bit_length()-1
        return max(v*W*cap(lm^l,hm^h) for l,h,v,p in lists[i] if l&lm==l and h&hm==h)
    nodes=0;under=0;over=0
    tail=beta_factor/(1-S)
    def search(lm,hm,actual,weighted,roots):
        nonlocal nodes,under,over
        nodes+=1
        if actual>=2:over+=1;return None
        if weighted*cap(lm,hm)*tail<target:under+=1;return None
        if lm:
            i=(lm&-lm).bit_length()-1
            for l,h,v,p in lists[i]:
                if l&lm==l and h&hm==h:
                    w=search(lm^l,hm^h,actual*v,weighted*v*W,roots+(p,))
                    if w is not None:return w
            return None
        if not hm:return (roots,actual,weighted*tail)
        i=(hm&-hm).bit_length()-1
        for h,v,p in hlists[i]:
            if h&hm==h:
                w=search(0,hm^h,actual*v,weighted*v*W,roots+(p,))
                if w is not None:return w
        return search(0,hm^(1<<i),actual,weighted,roots)
    U=f*cap(alllow,allh)*tail
    witness=search(alllow,allh,f,f,())
    stats=(nodes,under,over,cap.cache_info().currsize)
    cap.cache_clear()
    return U,witness,stats
rows=[];counts=[0,0,0,0];s2=[];t=time.monotonic();limit=False
for ps,f,w,support in survive:
    U,witness,stats=solve(ps,f,beta)
    counts=[x+y for x,y in zip(counts,stats)]
    if witness:
        rr,actual,upper=witness
        high=frozenset().union(*(high_nodes[p] for p in rr));ss=set(support)|set(high)
        # Recompute exact witness product and support supply, independently of the DP state.
        assert prod((F(p+1,p) for p in ss),start=F(1))==actual
        supplied=[q for p in ss for q in children(p+1)]
        assert len(supplied)==len(set(supplied)) and set(supplied)<=ss
        assert set(ss)-set(supplied)==set(rr)|{3,313}
        assert actual<2 and upper>=target
        # Record whether a witness survives even for beta factor tending to 1.
        U0,w0,st0=solve(ps,f,F(1))
        counts=[x+y for x,y in zip(counts,st0)]
        if w0:s2.append(ps)
        rows.append(dict(low_roots=ps,upper=str(U),witness_roots=rr,witness_support=sorted(ss),witness_F=str(actual),witness_upper=str(upper),beta1_survives=w0 is not None,beta1_witness_roots=w0[0] if w0 else None,beta1_witness_F=str(w0[1]) if w0 else None,beta1_witness_upper=str(w0[2]) if w0 else None))
print('prior',len(survive),'remaining',len(rows),'beta1',len(s2),'counts',counts,'limit',limit,'elapsed',time.monotonic()-t,flush=True)
result=dict(B=B,C=C,previous=len(survive),remaining=len(rows),beta1_remaining=len(s2),nodes=counts[0],under=counts[1],overshoot=counts[2],DP_states=counts[3],complete=not limit,rows=rows)
Path(__file__).with_name('interval.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
