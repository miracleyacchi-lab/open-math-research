#!/usr/bin/env python3
"""Exact regression controls for the lattice-scale norm obstruction, not H2 solutions."""
from fractions import Fraction as F
from itertools import accumulate
from math import prod, ceil
from random import Random
from functools import lru_cache
import json
import sympy as sp

rng=Random(105220261204)

def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out

def ev(a,x):
    z=0
    for v in reversed(a): z=z*x+v
    return z

def norm(a): return sum(map(abs,a))
def mono(a,j,c): return [F(0)]*j+[c*x for x in a]
def rem(h,B):
    j=(2*h+B)//(2*B)
    return j,h-j*B

def labels(beta,gamma,hw,children):
    ps=[]
    for (h,w),ch in zip(hw,children): ps.append(beta**h*gamma**w*prod(ps[i] for i in ch)-1)
    return ps

def paths(children,roots,reverse=False):
    # One chosen child per nonleaf: partitions into as many paths as leaves.
    unused=set(range(len(children))); lengths=[]
    while unused:
        v=(min if reverse else max)(unused)
        # A path is followed down from its highest remaining vertex.
        if reverse: v=max(unused)
        length=0
        while True:
            assert v in unused
            unused.remove(v); length+=1
            if not children[v]: break
            v=(max if reverse else min)(children[v])
        lengths.append(length)
    assert sum(lengths)==len(children)
    assert len(lengths)==sum(not x for x in children)
    return lengths

def poly_audit(beta,gamma,hw,children,roots,ps,H,rep,c=1,n=None):
    E=[]; polys=[]; integer=[]; plus=[]; ex=0
    for v,((h,w),(j,d),ch) in enumerate(zip(hw,rep,children)):
        assert j>=0 and h==j*H+d and h>=0 and (j or d>=0)
        a=[F(1)]; b=[F(1)]
        for i in ch: a=mul(a,polys[i]); b=mul(b,integer[i])
        a=mono(a,j,F(beta)**d*gamma**w); a[0]-=1
        e=sum(E[i] for i in ch)+max(0,-d)
        b=mono(b,j,beta**max(0,d)*gamma**w); b[0]-=beta**e
        assert all(x.denominator==1 for x in b)
        assert b==[beta**e*x for x in a] and ev(a,beta**H)==ps[v]
        assert a[-1]>0
        u=beta**max(0,d)*gamma**w*prod(plus[i] for i in ch)+1
        assert norm(a)<=u
        E.append(e); polys.append(a); integer.append(b); plus.append(u)
    p=[F(c)]; e=sum(E[i] for i in roots)
    for i in roots: p=mul(p,integer[i])
    R=sum(abs(d)+3*w for (_,w),(_,d) in zip(hw,rep))
    m=prod(beta**max(0,d)*gamma**w for (_,w),(_,d) in zip(hw,rep))
    gs=[prod(l+1 for l in paths(children,roots,rev)) for rev in (False,True)]
    G=min(gs); N=len(hw); L=sum(not x for x in children)
    assert prod(plus[i] for i in roots)<=m*G
    assert norm(p)<=c*beta**R*G
    assert G<=(N+1)**L
    assert ev(p,beta**H)==beta**e*c*prod(ps[i] for i in roots)
    if n is not None:
        assert H<=n and c*prod(ps[i] for i in roots)==beta**n+1
        q,r=rem(n,H); assert q>=1 and 2*abs(r)<=H
        z=[beta**max(0,-r)*x for x in p]; target=[0]*(q+1)
        target[0]=beta**(e+max(0,-r)); target[q]=beta**(e+max(0,r))
        z+= [F(0)]*max(0,len(target)-len(z))
        for i,x in enumerate(target): z[i]-=x
        assert any(z) and ev(z,beta**H)==0
        assert all(x.denominator==1 for x in z)
        assert beta**H+1<=norm(z)<=beta**(abs(r)+R)*(c*G+2)
        D=L*(N+1).bit_length()+(c+2).bit_length()
        assert H<2*(R+D)
    return R,G,L,p,e

def approximate(hs,B,Q):
    # Exact integer version of simultaneous pigeonhole approximation.
    boxes={}
    for s in range(Q**len(hs)+1):
        div=[divmod(s*h,B) for h in hs]
        key=tuple(r*Q//B for _,r in div)
        if key in boxes:
            t,old=boxes[key]; q=s-t; js=[x-y for (x,_),y in zip(div,old)]
            assert 1<=q<=Q**len(hs) and all(j>=0 for j in js)
            assert all(abs(q*h-j*B)*Q<B for h,j in zip(hs,js))
            return q,js
        boxes[key]=(s,[x for x,_ in div])
    raise AssertionError('pigeonhole')

def compress(hw,B,marked):
    K=len(marked); Q=8*(K+1); M=Q**K
    reg=[rem(h,B) for h,w in hw]
    R0=sum(abs(d) for i,(j,d) in enumerate(reg) if i not in marked)+3*sum(w for h,w in hw)
    q,js=approximate([hw[i][0] for i in marked],B,Q)
    H,s=divmod(B,q)
    assert B==q*H+s and 0<=s<q
    rep=[(q*j,d+j*s) for j,d in reg]
    for i,j in zip(marked,js): rep[i]=(j,hw[i][0]-j*H)
    R1=sum(abs(d)+3*w for (_,w),(_,d) in zip(hw,rep))
    n=sum(h for h,w in hw)
    assert F(q*R1)<=M*R0+F(K*B,Q)+F(M*M*(n+R0),B)+F(M*K,Q)
    return H,rep,R0,R1,M,s

@lru_cache(None)
def factor(n):
    f={int(p):int(e) for p,e in sp.factorint(n).items()}
    assert prod(p**e for p,e in f.items())==n
    assert all(p<2**64 and sp.isprime(p) for p in f)
    return f

def source(beta,n):
    gamma=5 if beta==2 else 2
    f=factor(beta**n+1); c=prod(p**e for p,e in f.items() if p in (2,5)); roots=set(f)-{2,5}
    if any(f[p]!=1 for p in roots): return None
    seen=set(roots); pending=list(roots)
    while pending:
        p=pending.pop()
        for q,e in factor(p+1).items():
            if q in (2,5): continue
            if e!=1 or q in seen: return None
            seen.add(q); pending.append(q)
    ps=sorted(seen); ix={p:i for i,p in enumerate(ps)}
    fs=[factor(p+1) for p in ps]
    hw=[(f.get(beta,0),f.get(gamma,0)) for f in fs]
    ch=[[ix[q] for q in f if q not in (2,5)] for f in fs]
    rr=sorted(ix[p] for p in roots)
    assert labels(beta,gamma,hw,ch)==ps
    if sum(h for h,w in hw)>n or c>25:return None
    return gamma,hw,ch,rr,ps,c

def leaf_bound(hw,ch,ps,beta,B,marked):
    R0=sum(abs(rem(h,B)[1]) for i,(h,w) in enumerate(hw) if i not in marked)+3*sum(w for h,w in hw)
    unperturbed=[i for i,(h,w) in enumerate(hw) if not ch[i] and i not in marked and w==0 and rem(h,B)[1]==0]
    assert all(ps[i]==beta**hw[i][0]-1 for i in unperturbed)
    assert len(unperturbed)<=int(beta==2)
    L=sum(not x for x in ch)
    assert L<=R0+len(marked)+int(beta==2)
    return L,R0

def cutoff(C,k,alpha,theta):
    assert alpha>theta and (k==0 or 2*alpha>1)
    delta=alpha-theta; p,b=delta.numerator,delta.denominator
    M=(8*(k+1))**k; D=(C+2).bit_length(); A=(2 if k==0 else 8)*M*(C+k+1)
    j=ceil(2/delta)
    def good(j):
        first=2**(p*j)>=(A*(j+8+D))**b
        eta=2*alpha-1
        second=k==0 or 2**(eta.numerator*j)>=(8*M*M*(C+1))**eta.denominator
        return first and second
    while not good(j):j+=1
    assert good(j) and all(good(j+i) for i in range(1,21))
    return j

def main():
    random_forests=negative=sturm=0
    for _ in range(450):
        beta=rng.choice((2,5));gamma=5 if beta==2 else 2; N=rng.randint(1,9); H=rng.randint(2,10)
        ch=[[] for i in range(N)]; roots=[]
        for i in range(N):
            if i==N-1 or rng.randrange(4)==0:roots.append(i)
            else:ch[rng.randrange(i+1,N)].append(i)
        hw=[(rng.randint(1 if beta==2 else 0,2*H+2),rng.randint(1 if beta==5 else 0,2)) for i in range(N)]
        ps=labels(beta,gamma,hw,ch); rep=[rem(h,H) for h,w in hw]
        R,G,L,p,e=poly_audit(beta,gamma,hw,ch,roots,ps,H,rep)
        negative+=sum(d<0 for j,d in rep); random_forests+=1
        if _<55 and len(p)>1:
            x=sp.Symbol('x'); P=sp.Poly.from_list([int(y) for y in reversed(p)],x)
            assert P.count_roots(0,sp.oo)>0;sturm+=1
    approximation=0; signed=0
    for _ in range(1500):
        B=rng.randint(2,100000);hw=[(rng.randint(0,10*B),rng.randrange(4)) for i in range(rng.randint(1,30))]
        marks=sorted(rng.sample(range(len(hw)),rng.randrange(min(4,len(hw))+1)))
        H,rep,R0,R1,M,s=compress(hw,B,marks)
        approximation+=1;signed+=sum(d<0 for j,d in rep)
    cases=[];exact=exceptions=0
    for beta,lim in ((2,63),(5,27)):
        for n in range(2,lim+1):
            row=source(beta,n)
            if row is None:continue
            gamma,hw,ch,roots,ps,c=row;N=len(hw);L=sum(not x for x in ch)
            cases.append([beta,n,N,c])
            for B in range(2,n+1):
                rep=[rem(h,B) for h,w in hw]
                R,G,LL,p,e=poly_audit(beta,gamma,hw,ch,roots,ps,B,rep,c,n)
                assert LL==L;leaf_bound(hw,ch,ps,beta,B,[]);exact+=1
                for K in range(1,min(3,N)+1):
                    marks=sorted(rng.sample(range(N),K)); H,rep,R0,R1,M,s=compress(hw,B,marks)
                    leaf_bound(hw,ch,ps,beta,B,marks)
                    D=L*(N+1).bit_length()+(c+2).bit_length();U=1+R0+D
                    assert B<8*M*U or B*B<8*M*M*(n+R0)
                    if H>=1:
                        poly_audit(beta,gamma,hw,ch,roots,ps,H,rep,c,n)
                    exceptions+=1
    roots=0
    for _ in range(1000):
        x=rng.randint(2,10000); p=[F(rng.randint(-100,100)) for i in range(rng.randint(1,10))]
        if p[-1]==0:p[-1]=1
        z=mul(p,[-x,1]);assert ev(z,x)==0 and norm(z)>=x+1;roots+=1
    caps=[]
    for C in (0,1,10,100):
        for k in (0,1,2,4):
            for alpha,theta in [(F(1,3),F(1,4)),(F(2,3),F(1,3)),(F(3,4),F(1,2)),(F(9,10),F(4,5))]:
                if k and alpha<=F(1,2):continue
                caps.append([C,k,str(alpha),str(theta),cutoff(C,k,alpha,theta)])
    assert pow(2,50,125)==124 and pow(2,20,125)!=1
    assert pow(2,50,41)==40 and pow(2,50,101)==100
    assert sp.isprime(41) and sp.isprime(101) and 42%3==102%3==0
    assert sp.isprime(2**31-1) and 31>=2*(0+(1+1).bit_length()+(1+2).bit_length())
    print(json.dumps(dict(random_forests=random_forests,negative_residuals=negative,sturm_controls=sturm,approximation_controls=approximation,compressed_negative_residuals=signed,source_cases=cases,full_source_lattice_controls=exact,exception_controls=exceptions,integer_root_controls=roots,caps=caps,source_five_cap_controls=True,missing_full_source_negative_control=True),indent=2))
if __name__=='__main__':main()
