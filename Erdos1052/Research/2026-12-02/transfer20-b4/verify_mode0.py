"""Independent no-3 residual five-source check (X=20,e=4 mod 8).
Fraction-based recursive enumeration, no terminal inversion or root-cap pruning.
Every rejection of a composite is by a necessary prime condition.
"""
from fractions import Fraction as F
from math import prod
from itertools import combinations
from functools import lru_cache
from collections import Counter
import json,sys,time
X=20; y=(5**X).bit_length()-1; base={79,157,313}; baseF=F(320,313)
T=F(2**(y+1),5**X)/baseF
D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
def eok(e):return e>=41 and e%8==4 and not any(e%(2*d)==d for d in D) and not any(e%d==0 for d in (11497,18013,11071))
@lru_cache(500000)
def possible(p):
    if p<=1 or p in (3,5):return False
    # Independent sieve and direct strong-test powers rather than squaring.
    for d in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if p==d:return True
        if p%d==0:return False
    n=p-1;s=0
    while n%2==0:s+=1;n//=2
    for b in (2,3,5,7):
        if pow(b,n,p)!=1 and all(pow(b,n*2**i,p)!=p-1 for i in range(s)):return False
    return True

def run(maxnodes=3000000,seconds=12):
    start=time.monotonic(); st=[((),1,y-6,0,F(1))]; c=Counter(); survivors=[]; maxcap=0
    while st:
        if c['nodes']>=maxnodes or c['nodes']%512==0 and time.monotonic()-start>seconds:break
        roots,last,H,w,f=st.pop(); c['nodes']+=1
        if f>=T:c['upper']+=1;continue
        if H==0:
            c['terminal']+=1;e=X+1+w
            if eok(e) and f==T*F(5**e,5**e+1):survivors.append(dict(e=e,roots=roots))
            continue
        E=max(41,X+1+w)
        E+= (4-E)%8
        while not eok(E) or T*F(5**E,5**E+1)<=f:E+=8
        L=T*F(5**E,5**E+1)
        hi=int(H*L/(L-f));lo=max(last+1,int(f/(T-f))+1);maxcap=max(maxcap,hi)
        if hi<lo:c['empty_interval']+=1;continue
        c['expanded']+=1
        for k in range(len(roots)+1):
            for cs in combinations(roots,k):
                m=prod(cs); rest=tuple(q for q in roots if q not in cs)
                for h in range(1,H+1):
                    if h==H and h>1:continue
                    t=0;v=m*2**h
                    while v<=hi+1:
                        p=v-1
                        if p>=lo and p not in base and p%3==1:
                            c['tested']+=1
                            if possible(p):
                                # Any final prime root must meet this necessary condition.
                                if H==h:
                                    e=X+1+w+t
                                    if not eok(e) or any(pow(5,e,q)!=q-1 for q in rest+(p,)):
                                        c['root_congruence']+=1;v*=5;t+=1;continue
                                st.append((rest+(p,),p,H-h,w+t,f*F(p+1,p)));c['admitted']+=1
                            else:c['composite']+=1
                        v*=5;t+=1
    print(json.dumps(dict(status='OPEN_RESOURCE' if st else ('OPEN_SURVIVORS' if survivors else 'CLOSED'),counts=dict(c),pending=len(st),maxcap=str(maxcap),survivors=survivors),indent=2,sort_keys=True))
if __name__=='__main__':run()
