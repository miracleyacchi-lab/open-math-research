"""Independent exact verification of X=20, e=4 mod 8, 3 in D5.
Different candidate ordering, power table, Miller--Rabin bases, terminal
subset inversion, source-root test, and bound arithmetic from search.py.
Safe over-enumeration: no candidate is declared prime from a modular test.
Checkpointing records all unprocessed branches; stopping is OPEN.
"""
import json,time,sys
from bisect import bisect_left,bisect_right
from itertools import combinations
from functools import lru_cache
from math import prod,gcd
from collections import Counter
from pathlib import Path
X=20; Y=(5**X).bit_length()-1; H0=Y-6; C=626; base={79,157,313}
# T=2^41*313/5^21 after cancellation (320=2^6*5).
A=2**(Y-5)*313; B=5**(X+1)
assert A*320*5**X==B*2**(Y+1)*313
P=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61)
MR=(2,325,9375,28178,450775,9780504,1795265022)
@lru_cache(500000)
def possible(p):
    if p<2 or p in (3,5):return False
    for q in P:
        if p==q:return True
        if p%q==0:return False
    k=0;d=p-1
    while d%2==0:d//=2;k+=1
    for b in MR:
        if b%p==0:continue
        if pow(b,d,p)!=1 and all(pow(b,d*2**i,p)!=p-1 for i in range(k)):return False
    return True
@lru_cache(500000)
def canroot(p):
    # 3 cannot be a source root for even e; source product is 1 mod3.
    # Because at most one ordinary prime 2 mod3 can occur, such prime
    # also cannot be a root. All remaining roots have h=1 and order
    # of 5 with two-adic valuation 3.
    if p%3!=1 or p%8!=1:return False
    odd=p-1
    while odd%2==0:odd//=2
    return pow(5,4*odd,p)==p-1
D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
def eok(e):return e>=41 and e%8==4 and all(e%(2*d)!=d for d in D) and all(e%p!=0 for p in (11497,18013,11071))
@lru_cache(4096)
def e_candidates(w):
    E=max(41,X+1+w);E+=(4-E)%8
    while not eok(E):E+=8
    return E,5**E

def bounds(N,R,w,H,last):
    gap=A*R-B*N
    if gap<=0:return None
    e,z=e_candidates(w)
    # Least admissible e such that (5^e/(5^e+1))*T>N/R.
    while gap*z<=B*N:
        e+=8;z*=390625
        while not eok(e):e+=8;z*=390625
    return max(last+1,B*N//gap+1), H*A*R*z//(gap*z-B*N)

def split_roots(roots,limit):
    # Recursive increasing-index subsets rather than primary mask enumeration.
    def rec(i,m,rem,used):
        if i==len(roots):
            yield m,rem
            return
        q=roots[i]
        yield from rec(i+1,m,rem+(q,),used)
        if m*q<=limit:yield from rec(i+1,m*q,rem,used+(q,))
    yield from rec(0,1,(),())

def run(maxnodes=5000000,seconds=14):
    ck=Path(__file__).with_name('independent1_checkpoint.json')
    if ck.exists():
        v=json.loads(ck.read_text());stack=[(tuple(rs),l,H,w,N,R) for rs,l,H,w,N,R in v['stack']];count=Counter(v['counts']);maxcap=v['maxcap'];maxlabel=v['maxlabel'];survivors=v['survivors']
    else:
        stack=[((3,),3,H0-2,0,4,3)];count=Counter();maxcap=maxlabel=0;survivors=[]
    start=time.monotonic()
    while stack:
        if count['nodes']>=maxnodes or count['nodes']%512==0 and time.monotonic()-start>seconds:break
        roots,last,H,w,N,R=stack.pop();count['nodes']+=1
        if H==0:
            count['terminal']+=1;e=X+1+w
            if eok(e) and C*R==5**e+1:survivors.append({'e':e,'roots':roots})
            continue
        bnd=bounds(N,R,w,H,last)
        if bnd is None:count['upper']+=1;continue
        lo,hi=bnd;maxcap=max(maxcap,hi)
        if hi<lo:count['empty_interval']+=1;continue
        if H==1:
            count['one_terminal']+=1
            # Enumerate surviving roots U rather than enumerate possible t.
            # (2*C*R-5^(X+1+w))*5^t=C*U+1
            Dn=2*C*R-5**(X+1+w)
            if Dn<=0:continue
            elig=tuple(p for p in roots if canroot(p))
            for k in range(len(elig)+1):
                for remain in combinations(elig,k):
                    u=prod(remain);v=C*u+1
                    if v%Dn:continue
                    z=v//Dn;t=0
                    while z>1 and z%5==0:z//=5;t+=1
                    if z!=1:continue
                    p=2*(R//u)*5**t-1;e=X+1+w+t
                    if lo<=p<=hi and p not in base and eok(e) and possible(p) and canroot(p):
                        assert C*u*p==5**e+1;survivors.append({'e':e,'roots':remain+(p,)})
            continue
        count['expanded']+=1
        pw=[1]
        while pw[-1]*5<=hi+1:pw.append(pw[-1]*5)
        children=[]
        for m,rem in split_roots(roots,(hi+1)//2):
            for h in range(1,H):
                M=m*2**h
                if M>hi+1:break
                l=bisect_left(pw,(lo+1+M-1)//M);r=bisect_right(pw,(hi+1)//M)
                for t in range(l,r):
                    p=M*pw[t]-1
                    if p in base or p in (3,5) or p<2:continue
                    if p%3==2 and m%3!=0:count['three_rule']+=1;continue
                    count['tested']+=1
                    if not possible(p):count['composite']+=1;continue
                    Rn=(R//m)*p;Nn=N*2**h*pw[t];rn=rem+(p,)
                    if A*Rn<=B*Nn:count['next_upper']+=1;continue
                    if H-h==1:
                        bad=prod(q for q in rn if not canroot(q))
                        nxt=bounds(Nn,Rn,w+t,1,p)
                        assert nxt is not None
                        if 2*bad-1>nxt[1]:count['forced_parent']+=1;continue
                    children.append((rn,p,H-h,w+t,Nn,Rn));maxlabel=max(maxlabel,p)
        # Deliberately traverse the opposite order from the primary search.
        stack.extend(children);count['admitted']+=len(children)
    if stack:
        ck.write_text(json.dumps(dict(stack=stack,counts=dict(count),maxcap=maxcap,maxlabel=maxlabel,survivors=survivors)))
    elif ck.exists():ck.unlink()
    print(json.dumps(dict(status='OPEN_RESOURCE' if stack else ('OPEN_SURVIVORS' if survivors else 'CLOSED'),counts=dict(count),pending=len(stack),maxcap=str(maxcap),maxlabel=str(maxlabel),survivors=survivors),indent=2,sort_keys=True))
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 5000000,float(sys.argv[2]) if len(sys.argv)>2 else 14)
