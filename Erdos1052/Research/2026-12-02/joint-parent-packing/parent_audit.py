"""Refine the prior full-range high-dyadic certificate with simultaneous parent compatibility.
Run with path to the prior report's refine.py. Stdlib integer/Fraction only.
"""
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from pathlib import Path
from contextlib import redirect_stdout
import runpy,sys,io,json,time

prior=Path(sys.argv[1]).resolve()
with redirect_stdout(io.StringIO()):
    r=runpy.run_path(str(prior))
B,C=r['B'],r['C'];fixed=r['fixed'];clhigh=r['clhigh'];cl=r['cl'];leaf_id=r['leaf_id'];children=r['children'];survive=r['survive']
# Each compatible closure <=C has an exact list of low entry vertices and high leaves.
low_entries={};value={};high_count={};high_nodes={}
for p in clhigh:
    ch=children(p+1)
    low_entries[p]=frozenset([p]) if p<=B else frozenset().union(*(low_entries[q] for q in ch))
    high_nodes[p]=frozenset() if p<=B else frozenset([p]).union(*(high_nodes[q] for q in ch))
    value[p]=prod((F(q+1,q) for q in high_nodes[p]),start=F(1))
    high_count[p]=len(high_nodes[p])
L=len(r['leaves']);H=len(leaf_id)-L;allh=(1<<H)-1
S=r['S']-sum((F(2,p+1) for p in r['leafhigh'] if p<=C),F(0))
assert 0<S<r['S']
W=F(C+2,C);beta=r['beta_cap'];target=r['target'];tail=beta/(1-S)
# An upper bound on product of high-only subtrees. A missing high leaf can be skipped.
# Each selected component counts its tail once, including multiple low entries.
opt={}
for p,m in clhigh.items():
    if not low_entries[p]:
        hm=m>>L;assert hm
        w=value[p]*W
        opt[hm]=max(opt.get(hm,F(0)),w)
@lru_cache(None)
def highcap(m):
    if not m:return F(1)
    b=m&-m
    return max([highcap(m^b)]+[w*highcap(m^s) for s,w in opt.items() if s&b and s&m==s])
# First solve only the 1667 low prefixes not already excluded in the previous run.
rows=[];states=0;maxU=F(0);start=time.monotonic()
for ps,f,w,support in survive:
    ids={p:1<<i for i,p in enumerate(ps)};alllow=(1<<len(ps))-1
    choices={}
    for p,m in clhigh.items():
        es=low_entries[p]
        if not es or not es<=ids.keys():continue
        lm=sum(ids[q] for q in es);hm=m>>L
        # Low entries are exactly entire selected low closures: no incompatible partial attachments.
        key=(lm,hm);z=value[p]*W
        if key not in choices or z>choices[key][0]:choices[key]=(z,p)
    lists=[[(lm,hm,z,p) for (lm,hm),(z,p) in choices.items() if lm>>i&1] for i in range(len(ps))]
    @lru_cache(None)
    def cap(lm,hm):
        if not lm:return highcap(hm),()
        i=(lm&-lm).bit_length()-1;best=F(0);witness=()
        for l,h,z,p in lists[i]:
            if l&lm!=l or h&hm!=h:continue
            v,ps2=cap(lm^l,hm^h);v*=z
            if v>best:best=v;witness=ps2+(p,)
        assert best>0
        return best,witness
    ub,roots=cap(alllow,allh);U=f*ub*tail
    states+=cap.cache_info().currsize
    maxU=max(maxU,U)
    if U>=target:
        rows.append(dict(low_roots=ps,prefix=sorted(support),U=str(U),low_F=str(f),chosen_roots=roots))
    cap.cache_clear()
print('B',B,'C',C,'prior_survivors',len(survive),'refined_survivors',len(rows),'DP_states',states,'S_C',str(S),'max_U',float(maxU),'high_leaves',H,'elapsed',time.monotonic()-start,flush=True)
result=dict(B=B,C=C,prior_survivors=len(survive),remaining=len(rows),excluded=len(survive)-len(rows),DP_states=states,high_leaf_count=H,high_only_masks=len(opt),S_C=str(S),max_U=str(maxU),rows=rows)
Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
