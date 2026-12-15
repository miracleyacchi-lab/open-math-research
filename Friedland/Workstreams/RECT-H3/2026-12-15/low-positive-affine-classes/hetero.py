from gates import states,positive,at,smallgate
from fractions import Fraction as F
from collections import Counter
import json
from functools import lru_cache
@lru_cache(None)
def allsets(t,C):
    return [tuple(w for w in range(1,t) if mask&(1<<(w-1))) for mask in range(1,1<<(t-1)) if sum(w for w in range(1,t) if mask&(1<<(w-1)))==C]

def hetero(t,a,d,n,S):
    u,q=divmod(n,t-1);eta=bool(q);m=u+eta;s=t-q
    if not u:return None,'zero-u'
    g=t*(t-1)-d;C=(g+1)//2;k=t-s//2-1 if q else t-1
    if not positive(S,lambda L:at(S,L,t)-m-22):return None,'hall'
    if not smallgate(t,a,d,1,S) or (eta and not smallgate(t,a,d,s,S)):return None,'geom'
    sets=allsets(t,C)
    for JA in sets:
     if 1 not in JA:continue
     for JB in sets:
      for frac in (F(1,2),F(2,3),F(3,4),F(4,5),F(1,3),F(1,4),F(1,5),F(5,6)):
        def v(L):return at(S,L,t)-m
        def na(L):return frac*v(L)-1
        def nb(L):return (1-frac)*v(L)-1
        # lower bound on unused units; excludes one group H from bridge donor pool
        def U(L):return na(L)+(nb(L) if 1 in JB else 0)-(F(v(L)+m+1,2) if d%2 else F(m,2))-1
        jlist=sorted(set(JA)|set(JB))
        if not q or max(jlist)<=k:
            if all(positive(S,lambda L,w=w:U(L)+na(L)*sum(x for x in JA if 2<=x<w)+nb(L)*sum(x for x in JB if 2<=x<w)-m*(w-1)) for w in jlist if w>1) and positive(S,lambda L:U(L)-m):
                return (JA,JB,str(frac),'allshort'),'ok'
        else:
            # Use type B nonunits for intermediate. Try swapped lists if useful by outer search.
            P=sum(w for w in JB if 2<=w<=k)
            if not P:continue
            def p(L):return F(q*(L-2*t+q+1)+d+1,2*P)+1
            if not positive(S,lambda L:nb(L)-p(L)):continue
            if not positive(S,lambda L:U(L)-k+1-u):continue
            if all(positive(S,lambda L,w=w:U(L)-k+1+na(L)*sum(x for x in JA if 2<=x<w)+(nb(L)-p(L))*sum(x for x in JB if 2<=x<w)-u*(w-1)) for w in jlist if w>1):
                return (JA,JB,str(frac),'long'),'ok'
    return None,'packing'
def main():
 for t in range(6,8):
    fails=json.load(open(f'direct{t}.json'))['failed']
    covered=[];failed=[]
    for a,d,n,lo,hi,step,why in fails:
        S=states(t,a,d,n)
        val,reason=hetero(t,a,d,n,S)
        if val:covered.append((a,d,n,lo,hi,step,val))
        else:failed.append((a,d,n,lo,hi,step,reason))
    print(t,'covered',len(covered),'rays',sum(x[4] is None for x in covered),'fail',Counter(x[-1] for x in failed),'rays',[(a,d,n,why) for a,d,n,lo,hi,step,why in failed if hi is None],flush=True)
    json.dump({'covered':covered,'failed':failed},open(f'hetero{t}.json','w'))
if __name__=='__main__':main()
