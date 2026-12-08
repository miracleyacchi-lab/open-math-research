from fractions import Fraction as F
from collections import deque
import json

# Only discard a candidate with a rigorous compositeness witness.
# Survivors need not be prime: this is an over-enumeration.
def maybe_prime(n):
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if n%p==0:return n==p
    t=n-1;s=0
    while t%2==0:s+=1;t//=2
    for a in (2,3,5,7,11,13,17,19):
        if a>=n:continue
        x=pow(a,t,n)
        if x in (1,n-1):continue
        for j in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def dfs(T,K,eta,forbid):
    L,U=T-eta,T+eta
    stack=[(1,F(1),(),0)];states=trials=maxcap=0
    while stack:
        prev,f,roots,w=stack.pop();states+=1
        assert states<300000 and f<L, 'not a closed certificate'
        cap=((2*len(roots)+2*(K-w)+F(8,3))*L/(L-f)).__floor__()-1
        maxcap=max(maxcap,cap)
        if cap<=prev:continue
        assert cap.bit_length()<=100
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
                        if ff<=U and maybe_prime(p):
                            rr=tuple(r for i,r in enumerate(roots) if not (mask>>i)&1)+(p,)
                            stack.append((p,ff,rr,w+v))
                    m*=2;h+=1
    return dict(states=states,trials=trials,maxcap=maxcap)

def bfs(T,K,eta,forbid):
    L,U=T-eta,T+eta
    ln,ld=L.numerator,L.denominator;un,ud=U.numerator,U.denominator
    queue=deque([(1,1,1,(),0)]);states=trials=maxcap=0
    while queue:
        prev,n,d,roots,w=queue.popleft();states+=1
        assert states<300000 and n*ld<ln*d, 'not a closed certificate'
        cap=(6*len(roots)+6*(K-w)+8)*ln*d//(3*(ln*d-ld*n))-1
        maxcap=max(maxcap,cap)
        if cap<=prev:continue
        assert cap.bit_length()<=100 and len(roots)<=20
        for mask in range(1<<len(roots)):
            z=1
            for i,r in enumerate(roots):
                if mask>>i&1:z*=r
            h=1
            while (2**h)*z<=cap+1:
                for v in range(K-w+1):
                    p=(2**h)*5**v*z-1
                    if p>cap:break
                    if p<=prev or not (h+v)%2 or p in (2,3,5) or p in forbid:continue
                    trials+=1
                    nn,dd=n*(p+1),d*p
                    if nn*ud<=un*dd and maybe_prime(p):
                        queue.append((p,nn,dd,tuple(r for i,r in enumerate(roots) if not (mask>>i)&1)+(p,),w+v))
                h+=1
    return dict(states=states,trials=trials,maxcap=maxcap)

# epsilon, c, T, remaining charge, e class (2 or 4), B, error bits
cases=[(-1,2,F(75,64),1,2,11,8),(-1,2,F(75,64),1,4,11,8),(-1,3,F(375,256),2,4,11,7),
(1,2,F(25,24),1,2,30,24),(1,2,F(25,24),1,4,30,24),(1,3,F(125,96),2,4,60,50),
(1,5,F(3125,3072),4,2,30,19),(1,5,F(3125,3072),4,4,30,19),
(-1,5,F(9375,8192),2,2,60,50),(-1,5,F(9375,8192),2,4,60,50)]

def lattice(eps,c,e,B):
    rho=F(1,2**(2*B));V=F(39,32) if e==2 else F(939,640)
    return [F(5**c,2**z)/F(3,2)**eps for z in range(1,3*c+2)
            if 1-rho<=F(5**c,2**z)/F(3,2)**eps<=V/(1-rho)]

if __name__=='__main__':
    # Every possible target in the stated ranges is covered.
    for eps,B,maxc in [(-1,11,4),(1,60,5)]:
        for c in range(1,maxc+1):
            for e in (2,4):
                expected=[T for s,k,T,K,ee,b,bits in cases if (s,k,ee)==(eps,c,e) and K==c-1]
                assert lattice(eps,c,e,B)==expected
    for eps,c,T,K,e,B,bits in cases:
        rho=F(1,2**(2*B));delta=F(B+1,2**(B+1));eta=F(1,2**bits)
        assert lattice(eps,c,e,B)==[T]
        assert T*(rho+delta)<eta and T*rho/(1-rho)<eta
        forbid=(7,13) if e==2 else (79,157,313)
        a,b=dfs(T,K,eta,forbid),bfs(T,K,eta,forbid)
        assert a==b
        print(json.dumps(dict(e=e,eps=eps,c=c,T=str(T),K=K,B=B,bits=bits,**a)),flush=True)
