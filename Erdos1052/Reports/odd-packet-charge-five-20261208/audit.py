"""All-size interval certificate. Resource guards are assertions, never exclusions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
from collections import deque
import json,sys
@lru_cache(maxsize=200000)
def possible_prime(n):
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if n%p==0:return n==p
    t=n-1;s=0
    while t%2==0:s+=1;t//=2
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        if a>=n:continue
        x=pow(a,t,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def primary(T,K,eta,forbid):
    L,U=T-eta,T+eta;stack=[(1,F(1),(),0,0)];states=trials=maxcap=maxdepth=0
    while stack:
        prev,f,roots,w,depth=stack.pop();states+=1;maxdepth=max(maxdepth,depth)
        assert states<=500000 and f<L,('unclosed',states)
        cap=((2*len(roots)+2*(K-w)+F(8,3))*L/(L-f)).__floor__()-1
        maxcap=max(maxcap,cap)
        if cap<=prev:continue
        assert cap.bit_length()<=150
        subs=[(0,1)]
        for i,r in enumerate(roots):
            subs += [(m|(1<<i),z*r) for m,z in subs if 2*z*r<=cap+1]
        for mask,z in subs:
            for v in range(K-w+1):
                m=2*5**v*z;h=1
                while m<=cap+1:
                    p=m-1
                    if p>prev and (h+v)%2 and p not in (2,3,5) and p not in forbid:
                        trials+=1;ff=f*F(p+1,p)
                        if ff<=U and possible_prime(p):
                            rr=tuple(r for i,r in enumerate(roots) if not (mask>>i)&1)+(p,)
                            stack.append((p,ff,rr,w+v,depth+1))
                    m*=2;h+=1
    return dict(states=states,trials=trials,maxcap=maxcap,maxdepth=maxdepth)

def independent(T,K,eta,forbid):
    L,U=T-eta,T+eta;ln,ld=L.numerator,L.denominator;un,ud=U.numerator,U.denominator
    todo=deque([(1,1,1,(),0,0)]);states=trials=maxcap=maxdepth=0
    while todo:
        prev,n,d,roots,w,depth=todo.popleft();states+=1;maxdepth=max(maxdepth,depth)
        assert states<=500000 and n*ld<ln*d,('unclosed',states)
        cap=(6*len(roots)+6*(K-w)+8)*ln*d//(3*(ln*d-ld*n))-1
        maxcap=max(maxcap,cap)
        if cap<=prev:continue
        assert cap.bit_length()<=150
        for k in range(len(roots)+1):
            if 2*prod(roots[:k])>cap+1:break
            for children in combinations(roots,k):
                z=prod(children)
                if 2*z>cap+1:continue
                h=1
                while 2**h*z<=cap+1:
                    for v in range(K-w+1):
                        p=2**h*5**v*z-1
                        if p>cap:break
                        if p<=prev or (h+v)%2==0 or p in (2,3,5) or p in forbid:continue
                        trials+=1;nn=n*(p+1);dd=d*p
                        if nn*ud<=un*dd and possible_prime(p):
                            rest=tuple(x for x in roots if x not in children)+(p,)
                            todo.append((p,nn,dd,rest,w+v,depth+1))
                    h+=1
    return dict(states=states,trials=trials,maxcap=maxcap,maxdepth=maxdepth)

if __name__=='__main__':
    method=sys.argv[1];ec=int(sys.argv[2]);fn={'primary':primary,'independent':independent}[method]
    B=55;T=F(9375,8192);eta=F(1,2**53);rho=F(1,2**(2*B));delta=F(B+1+4*5,24*2**B)
    V=F(39,32) if ec==2 else F(939,640)
    ts=[F(3*5**5,2**(z+1)) for z in range(1,17) if 1-rho<=F(3*5**5,2**(z+1))<=V/(1-rho)]
    assert ts==[T] and T*(rho+delta)<eta and T*rho/(1-rho)<eta
    out=fn(T,4,eta,(7,13) if ec==2 else (79,157,313))
    print(json.dumps(dict(status='closed',e_class=ec,T=str(T),K=4,B=B,bits=53,**out),sort_keys=True))
