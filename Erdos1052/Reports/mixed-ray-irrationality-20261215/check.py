from fractions import Fraction as F
from math import gcd,prod,isqrt
import random

def vp(n,p):
    assert n
    n=abs(n);v=0
    while n%p==0:n//=p;v+=1
    return v

def smooth_part(n,S):
    z=1
    for p in S:
        while n%p==0:n//=p;z*=p
    return z

def smooths(S,B):
    out=[1]
    for p in S:
        new=[]
        for t in out:
            while t<=B:new.append(t);t*=p
        out=new
    return sorted(t for t in out if t>=2)

def states(D,S):
    Q=prod(S)
    return {r for r in range(1,D+1) if gcd(r,D*Q)==1}

def graph_forward(D,S,parity=False,filtered=True):
    V=states(D,S) if filtered else {r for r in range(1,D+1,2) if gcd(r,D)==1}
    edges=set()
    for m in smooths(S,2*D):
        if parity and (vp(m,2)<1 or (vp(m,2)+vp(m,5))%2!=1):continue
        for r in range(D//m+1,2*D//m+1):
            t=m*r-D
            if r in V and t in V:edges.add((r,t,m))
    return V,edges

def graph_reverse(D,S,V,parity=False):
    out=set()
    for t in V:
        m=smooth_part(t+D,S)
        if m<2:continue
        if parity and (vp(m,2)<1 or (vp(m,2)+vp(m,5))%2!=1):continue
        r=(t+D)//m
        if r in V:out.add((r,t,m))
    return out

gs=vs=es=0
for S in [(2,),(5,),(2,5),(2,3,7),(3,5,7)]:
    for D in range(1,801):
        if gcd(D,prod(S))!=1:continue
        V,ed=graph_forward(D,S)
        assert ed==graph_reverse(D,S,V)
        assert len({t for r,t,m in ed})==len(ed)
        gs+=1;vs+=len(V);es+=len(ed)
print('independent forward/reverse graphs:',gs,'states:',vs,'edges:',es)
for D in [41,133,237,371,533,939]:
    V0,e0=graph_forward(D,(2,5),True,False)
    V,e=graph_forward(D,(2,5),True)
    assert e==graph_reverse(D,(2,5),V,True)
    deg0=max((sum(t==x for r,t,m in e0) for x in V0),default=0)
    deg=max((sum(t==x for r,t,m in e) for x in V),default=0)
    assert deg<=1
    print('H2-style graph',D,'maximum indegree before/after:',deg0,deg)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
rng=random.Random(1052)
paths=[]
for S in [(2,5),(2,3,7),(3,5,7)]:
    ms=smooths(S,120)
    for _ in range(100):
        p=rng.choice([q for q in range(3,100) if prime(q) and q not in S])
        ps=[p];ml=[]
        for i in range(8):
            cand=[(m,m*ps[-1]-1) for m in ms if m*ps[-1]-1<=10**8 and m*ps[-1]-1 not in S and prime(m*ps[-1]-1)]
            if not cand:break
            m,q=rng.choice(cand);ml.append(m);ps.append(q)
        paths.append((S,ps,ml))
tests=events=segments=ends=exits=initial_invalid=shared=0
for S,ps,ml in paths:
    tail=[F(0)]*len(ps)
    for j in range(len(ml)-1,-1,-1):tail[j]=(1+tail[j+1])/ml[j]
    for _ in range(30):
        dd=rng.randrange(1,70)
        r=rng.randrange(1,2*dd+1)
        ideal=F(r,dd);D=ideal.denominator;delta=ideal-tail[0]
        if delta<=0:continue
        tests+=1;shared+=gcd(D,prod(S))>1
        if ideal>1:
            assert delta>=F(1,D);initial_invalid+=1;continue
        E=len(S)+sum(vp(D,l) for l in S)
        num_events=0;seg=0;entry=ps[0];Dseg=D
        M=1
        for j,m in enumerate(ml):
            assert ideal==tail[j]+M*delta and 0<ideal<=1
            cur_alpha=ps[j]-ideal
            v={l:vp(cur_alpha.numerator,l)-vp(cur_alpha.denominator,l) for l in S}
            next_ideal=m*ideal-1
            if next_ideal>1:
                assert next_ideal-1>=F(1,D)
                assert delta>=F(1,D*(2*D+1)*M)
                exits+=1;break
            assert 0<next_ideal<=1 and m<=2*D
            event=any(m%l==0 and v[l]<=0 for l in S)
            if event:
                assert seg<=Dseg*entry;segments+=1;num_events+=1
                seg=0;entry=ps[j+1];Dseg=next_ideal.denominator
            else:
                T=tuple(l for l in S if v[l]>0)
                assert T and smooth_part(m,T)==m
                assert ideal.denominator==next_ideal.denominator==Dseg
                z=ideal.numerator;t=next_ideal.numerator
                assert gcd(z,prod(T))==gcd(t,prod(T))==1
                assert smooth_part(t+Dseg,T)==m
                seg+=1
            M*=m;ideal=next_ideal
            assert num_events<=E
        else:
            assert tail[-1]==0 and delta>=F(1,D*M)
            ends+=1
        assert num_events<=E and seg<=Dseg*entry
        events+=num_events;segments+=1
print('finite prime-ray controls:',len(paths),'prime labels:',sum(len(ps) for S,ps,ml in paths))
print('rational upper targets:',tests,'denominator shares S:',shared,'initial invalid:',initial_invalid,'exits:',exits,'valid endpoints:',ends)
print('events/segments:',events,segments)
assert tests and exits and ends and shared and events
print('PASS; exact arithmetic controls, not enumeration of UPN solutions')
