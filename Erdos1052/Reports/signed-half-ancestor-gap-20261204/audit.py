from collections import Counter
from fractions import Fraction as F
from math import prod, isqrt
from sympy import factorint, divisors, isprime
import json

C=Counter(); examples=[]; max_h=None

def v2(z):
    assert z != 0
    z=abs(z)
    return (z & -z).bit_length()-1

def exact_factor(z):
    if z==1:return {}
    f=factorint(z, limit=100000)
    if prod(int(p)**int(k) for p,k in f.items())!=z or not all(p<2**64 and isprime(p) for p in f):
        return None
    return {int(p):int(k) for p,k in f.items()}

def affine(s,eps,path,check_nonzero=False):
    # path ordered from source root to marked vertex
    Q=2**s+eps*2**((s+1)//2)+1
    p=path[-1]; h=v2(p+1); m=(s-1)//2
    M=[Q//path[0]]; B=[0]
    assert Q%path[0]==0 and M[0]%2
    for u,v in zip(path,path[1:]):
        assert (u+1)%v==0
        k=(u+1)//v; assert k%2==0 and k>=2
        M.append(M[-1]*k); B.append(B[-1]+M[-2])
    for v,Mi,Bi in zip(path,M,B): assert Q==Mi*v-Bi and 0<=Bi<Mi
    C['affine_prefix_identities']+=len(path)
    if not 3<=h<=m: return None
    x=2**h; d=s-2*h; Z=2**d; E=2**((d+1)//2); A=(p+1)//x
    assert d>=1 and d%2 and A%2==1
    assert (M[-1]+B[-1]+1)%x==0
    c=(M[-1]+B[-1]+1)//x; V=eps*E+c
    assert c>0 and A*M[-1]==Z*x+V
    assert A*c<4*Z and abs(V)<5*Z
    assert Z+c*V>0
    for Mi,Bi in zip(M,B):
        num=Z*(Bi+1)+c*V
        assert num>0 and num%Mi==0
        assert F(Bi+1,Mi)<=1
    assert M[0]<=Z+c*V<21*Z*Z
    for i in range(1,len(M)):
        k=M[i]//M[i-1]
        assert k<22*Z*Z
        if M[i]>2*abs(c*V): assert k<4*Z
    if V==0:
        assert eps==-1 and c==E and A==1 and M[0]==1 and M[-1]&(M[-1]-1)==0
        C['degenerate_affine_paths']+=1
        if check_nonzero: raise AssertionError('positive charge cannot give degeneracy')
        return (h,d,False)
    ell=len(path)-1
    assert 0<abs(V)<Z*x and v2(M[-1])==v2(V)<=d+2
    assert ell<=d+2
    assert A*M[-1]<40*Z*Z*(4*Z)**ell
    assert 2**(s-h)<45*Z*Z*(4*Z)**ell
    assert s-h<6+2*d+(d+2)*ell
    assert s<2*d*d+11*d+20
    assert 2*h+sum(v2(v+1) for v in path[:-1])<=s+2
    C['nondegenerate_affine_paths']+=1
    C['determinant_prefixes']+=len(path)
    return (h,d,True)

# Independent finite path controls: all odd (not necessarily prime) divisors
# of signed source and all odd descendants, for small s.
for s in range(7,26,2):
    for eps in (-1,1):
        Q=2**s+eps*2**((s+1)//2)+1
        stack=[(int(p),) for p in divisors(Q) if p>1 and p%2]
        while stack:
            path=stack.pop(); affine(s,eps,path); C['integer_paths']+=1
            p=path[-1]
            stack.extend(path+(int(r),) for r in divisors(p+1) if 1<r<p and r%2)

# Exact ordinary prime closures of signed halves. Count all rejections and
# unresolved factorizations; don't label locally admissible forests solutions.
def closure(Q):
    f=exact_factor(Q)
    if f is None:return None,'unresolved'
    w0=f.pop(5,0); seen=set(); parent={}; children={}; h={}; w={}
    if any(k!=1 for k in f.values()):return None,'collision'
    stack=[(p,None) for p in f]
    while stack:
        p,pa=stack.pop()
        if p in seen:return None,'collision'
        if p%3!=1:return None,'not_3_free'
        seen.add(p);parent[p]=pa
        fac=exact_factor(p+1)
        if fac is None:return None,'unresolved'
        h[p]=fac.pop(2,0); w[p]=fac.pop(5,0)
        assert h[p]>=1
        if any(k!=1 for k in fac.values()):return None,'collision'
        children[p]=list(fac);stack.extend((q,p) for q in fac)
    W=w0+sum(w.values())
    if W==0:return None,'zero_charge'
    return (seen,parent,children,h,w,w0,W),'admissible'

for s in range(7,62,2):
    m=(s-1)//2; z=F(1,2**m)
    for eps in (-1,1):
        Q=2**s+eps*2**(m+1)+1
        cfg,status=closure(Q); C['half_'+status]+=1
        if cfg is None:continue
        S,parent,ch,h,w,w0,W=cfg
        roots={p for p in S if parent[p] is None}
        assert all(p%4==1 and h[p]==1 for p in roots)
        Ftot=prod(F(p+1,p) for p in S)
        assert Q*Ftot==2**sum(h.values())*5**W
        examples.append({'s':s,'sign':eps,'W':W,'vertices':len(S),'max_h':max(h.values(),default=0),'abundance_lt_3_2':Ftot<F(3,2)})
        for p in sorted(S):
            up=[p];v=p
            while parent[v] is not None:v=parent[v];up.append(v)
            U=set(up); hp=sum(h[v] for v in U); wu=w0+sum(w[v] for v in U)
            boundary=(roots-U)|{v for u in U for v in ch[u] if v not in U}
            FU=prod(F(v+1,v) for v in U); V=F(Q,2**s)*FU
            assert V==F(2**hp*5**wu*prod(boundary),2**s)
            assert V!=1 and V.numerator%3!=0
            assert FU<=F(p+1,p-1)
            assert h[p]<=m
            C['prime_path_cuts']+=1
            ans=affine(s,eps,tuple(reversed(up)),True)
            if ans:
                hp0,d,_=ans; assert all(h[v]<=2*d+4 for v in S-{p})
                C['other_vertex_bounds']+=len(S)-1
                if max_h is None or hp0>max_h['h']:max_h={'s':s,'sign':eps,'p':p,'h':hp0,'d':d,'depth':len(up)-1}

# Exact endpoints of the rounding inequalities used in the general proof.
for m in range(3,301):
    x=F(1,2**m); fp=1+x+x*x/2; fm=1-x+x*x/2
    assert fp*x/(2-x)+x*x/2<x
    assert fp*x/(3-x)+x*x/2<x
    assert fm/(1-x)<1+2*x and fp/(1-x)<1+4*x
    C['rounding_endpoints']+=4
for d in range(1,400,2):
    Z=2**d; E=2**((d+1)//2)
    assert E*E==2*Z and E<=Z
    for c in (1,E//2,E,E+1,4*Z-1):
        assert Z+c*(c-E)==(c-E//2)**2+Z//2>0
        C['determinant_positivity']+=1
    for ell in range(d+3):
        assert 45*Z*Z*(4*Z)**ell<2**(6+2*d+(d+2)*ell)
        C['integer_bound_constants']+=1

print(json.dumps({'counts':dict(sorted(C.items())),'admissible_halves':examples,'largest_checked_h':max_h},sort_keys=True,indent=2))
