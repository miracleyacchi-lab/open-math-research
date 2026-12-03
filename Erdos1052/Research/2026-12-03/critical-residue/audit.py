"""Exact finite controls for critical-residual theorem; not a proof by enumeration."""
from fractions import Fraction as F
from math import prod,isqrt
from itertools import combinations
from random import Random
import json

def prime(p):
    return p>=2 and (p==2 or p%2 and all(p%d for d in range(3,isqrt(p)+1,2)))

def prime_factors(n):
    out=set(); d=2
    while d*d<=n:
        if n%d==0:
            out.add(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:out.add(n)
    return out

def validate(vertices,T,genuine):
    roots=set(); N=1; R=1; F0=F(1); gs=[T-1]; rs=[T.numerator-T.denominator];
    steps=[]; oldq=None; previous_update={}; unary=leaf=return_count=separated=0; marked=set()
    for idx,(q,m,ch) in enumerate(vertices,1):
        assert q>2 and q%2 and q!=5 and (oldq is None or q>oldq)
        assert not genuine or prime(q)
        assert len(ch)==len(set(ch)) and set(ch)<=roots and q+1==m*prod(ch)
        assert m%2==0 and prime_factors(m)<={2,5}
        U=R//prod(ch); oldr=rs[-1]
        roots.difference_update(ch);roots.add(q);R=prod(roots);N*=m;F0*=F(q+1,q)
        assert F0==F(N,R) and F0<T
        r=T.numerator*R-T.denominator*N; g=T/F0-1
        assert r==m*oldr-T.numerator*U and g==F(r,T.denominator*N)
        assert gs[-1]>g>0
        assert gs[-1]-g==(1+g)/q
        if not ch:
            leaf+=1;marked.update([idx-1,idx]);assert m*(gs[-1]-g)==1+gs[-1]
        if len(ch)==1:
            unary+=1
            if idx>=2 and len(steps[-1][2])==1 and ch[0]!=oldq:marked.update([idx-2,idx-1,idx])
            j=previous_update.get(ch[0])
            if j is not None:
                x,y,z,w=gs[j-1],gs[j],gs[-1],g
                assert m*(z-w)*(1+y)==(x-y)*(1+z)
                return_count+=1
                if j+1<idx:separated+=1;assert x>y>z>w>0
            previous_update[q]=idx
        steps.append((q,m,ch));oldq=q;gs.append(g);rs.append(r)
    for idx,(q,m,ch) in enumerate(vertices,1):
        if len(ch)==1:
            for j,(p,_,oldch) in enumerate(vertices[:idx-1],1):
                if len(oldch)==1 and p==ch[0] and j+1<idx and len(vertices[j][2])==1 and len(vertices[idx-2][2])==1:
                    # In an eventually unary interval, the endpoints of an interrupted ray are marked.
                    assert {j-1,j,idx-1,idx}<=marked
    return dict(vertices=len(vertices),unary=unary,leaves=leaf,returns=return_count,separated=separated,marked=len(marked),residuals=[str(r) for r in rs],marks=sorted(marked),F=str(F0))

def generated_forests():
    rng=Random(105203)
    out=[]
    alphabet=[2**h*5**t for h in range(1,9) for t in range(3)]
    for genuine,trials in [(True,180),(False,180)]:
        for _ in range(trials):
            roots=set(); verts=[];last=2;F0=F(1)
            for _ in range(rng.randrange(6,19)):
                opts=[]
                for c in [()]+[(q,) for q in sorted(roots)]+list(combinations(sorted(roots),2)):
                    for m in alphabet:
                        p=m*prod(c)-1
                        if not(last<p<=100000) or p%2==0 or p%5==0:continue
                        if genuine and not prime(p):continue
                        # Favor small candidates to allow long finite models.
                        opts.append((p,m,c))
                if not opts:break
                opts=sorted(set(opts))[:min(14,len(opts))]
                p,m,c=rng.choice(opts);verts.append([p,m,list(c)]);roots.difference_update(c);roots.add(p);last=p;F0*=F(p+1,p)
            if verts:
                T=F0+F(1,rng.randrange(2,12));out.append(dict(genuine=genuine,vertices=verts,T=str(T)))
    # Known actual UP number 87360: 3 on five side; 13 -> 7 on binary side.
    out.append(dict(genuine=True,vertices=[[3,4,[]],[7,8,[]],[13,2,[7]]],T='2',known_n=87360))
    return out

def strict_cases():
    n=0;Ux=Uxy=0
    for w,z,y,x in combinations([F(i,16) for i in range(1,25)],4):
        # U,V are positive S-unit-agnostic arithmetic models satisfying equation.
        U=(x-y)*(1+z)/(1+y)/(1-w/z); V=U*w/z
        assert (U-V)*(1+y)==(x-y)*(1+z)
        assert U>V>0 and U-V<x-y<x
        # Exact cancellations forced in the scale analysis must contradict strict y>z.
        assert U-V!=x-y
        assert not (U==x and V==y)
        if U==x:
            Ux+=1;assert V*(1+y)==y+x*(y-z)+y*z and V>y
        if U==x-y:
            Uxy+=1;assert V*(1+y)==U*(y-z) and V<U*y and V<U*(y-z)
        n+=1
    # positive-limit proof uses strict order against a fixed ell>0, with m integer.
    positive=0
    ell=F(1,3)
    for w,z,y,x in combinations([ell+F(i,100) for i in range(1,13)],4):
        for m in (2,4,10,20):
            neg=m*w;pos=[m*z,m*y*z,y,y*z];limits=[1,ell,F(1,m),ell/m]
            assert all(v/neg>l for v,l in zip(pos,limits));positive+=1
    return dict(strict_four_gap_models=n,U_equals_x=Ux,U_equals_x_minus_y=Uxy,positive_limit_ratio_controls=positive)

if __name__=='__main__':
    examples=generated_forests(); results=[validate(x['vertices'],F(x['T']),x['genuine']) for x in examples]
    with open('controls.json','w') as f:json.dump(examples,f,sort_keys=True,indent=2)
    counts={k:sum(r[k] for r in results) for k in ('vertices','unary','leaves','returns','separated','marked')}
    print(json.dumps(dict(genuine=sum(x['genuine'] for x in examples),relaxed=sum(not x['genuine'] for x in examples),counts=counts,scale_controls=strict_cases(),known_UP_residuals=results[-1]['residuals'],known_UP_marks=results[-1]['marks']),sort_keys=True,indent=2))
