"""Conditional odd-e/1951 audit. SciPy proposes certificates; exact verifier accepts them.
Requires modular_tail_bound.py from the previous run. No bound on actual primes.
"""
import json, argparse
from fractions import Fraction as F
from math import prod,isqrt
from array import array
from functools import lru_cache
from modular_tail_bound import P0,run,primes_to,log_interval
N=5_000_000; M=100_000_000; H=10**18

def model():
    j=run(N,0); P=j['candidates']; old={int(q):p for q,p in j['unknown_parent_minima'].items()}; Q=set(old)
    K=(M+1)//(2*min(Q)); sp=array('I',range(K+1))
    for d in range(2,isqrt(K)+1):
        if sp[d]==d:
            for i in range(d*d,K+1,d):
                if sp[i]==i:sp[i]=d
    @lru_cache(None)
    def fac(k):
        out={};orig=k
        if k>K: # small number of finite candidate factorizations
            for r in primes_to(isqrt(k)):
                if r*r>k:break
                while k%r==0:out[r]=out.get(r,0)+1;k//=r
            if k>1:out[k]=1
        else:
            while k>1:
                r=sp[k];out[r]=out.get(r,0)+1;k//=r
        assert prod(r**v for r,v in out.items())==orig
        return out
    owned={3}|{q for p in P0 for q in fac(p+1) if q not in (2,5)}
    frontier=P0-owned;small=primes_to(isqrt(M)); L={};tries=pt=0
    for q in sorted(Q):
        k=max(1,(N+2+2*q-1)//(2*q));k+=(1-k)%3
        while 2*q*k-1<=M:
            tries+=1
            if all(r in (2,5) or (r>q and v==1 and r%3==1 and r not in owned and (r>N or r in Q)) for r,v in fac(k).items()):
                p=2*q*k-1;pt+=1
                if all(p%d for d in small if d*d<=p):break
            k+=3
        p=2*q*k-1
        L[q]=max(old[q],p if p<=M else max(M+1,2*q-1))
    t={q:F(p+1,p-1) for q,p in L.items()}; ch={p:set(fac(p+1))-{2,5} for p in P};B=prod(F(p+1,p) for p in P0)
    T=F(j['tail']['tail_exact']); base=B*prod(t[q] for q in frontier)/(1-T)*(1+F(1,2**98))*(1+F(1,5**41)); w=[F(p+1,p)*t[p]/prod(t[q] for q in ch[p]) for p in P]
    ix={p:i for i,p in enumerate(P)};rows=[];rhs=[];labels=[]
    def add(label,row,b):labels.append(label);rows.append([F(x) for x in row]);rhs.append(F(b))
    for q in sorted(Q):
        row=[int(q in ch[p]) for p in P]
        if sum(row)>1:add(f'owner:{q}',row,1)
    for p in P:
        for q in sorted(ch[p]&set(P)):
            row=[0]*len(P);row[ix[p]]=1;row[ix[q]]=-1;add(f'closure:{p}:{q}',row,0)
    for i,p in enumerate(P):add(f'upper:{p}',[int(i==k) for k in range(len(P))],1)
    # log_interval returns certified bounds scaled by 10^24; H rescales to 10^6 log.
    upper=[F(log_interval(v)[1],H) for v in w];need=F(log_interval(2/base)[0],H)
    add('abundance',[-u for u in upper],-need)
    costs={'two':[fac(p+1).get(2,0) for p in P],'count':[1]*len(P)}
    return locals()

def exact_check(d,kind,certificate):
    P,rows,rhs,labels,costs=(d[k] for k in ('P','rows','rhs','labels','costs'))
    assert set(certificate)<=set(labels)
    y=[F(certificate.get(label,'0')) for label in labels];assert all(v>=0 for v in y)
    c=costs[kind];res=[c[i]+sum(yj*row[i] for yj,row in zip(y,rows)) for i in range(len(P))];assert min(res)>=0
    return -sum(a*b for a,b in zip(y,rhs))

def solve(d,kind):
    from scipy.optimize import linprog
    import numpy as np
    rows,rhs,labels,costs,P=(d[k] for k in ('rows','rhs','labels','costs','P'))
    c=costs[kind]; sol=linprog(c,A_ub=np.array(rows,dtype=float),b_ub=np.array(rhs,dtype=float),bounds=(0,None),method='highs');assert sol.success
    y=[max(F(0),F(round(-v*10**12),10**12)) for v in sol.ineqlin.marginals]
    for i,p in enumerate(P):
        deficit=-(c[i]+sum(yj*row[i] for yj,row in zip(y,rows)))
        if deficit>0:y[labels.index(f'upper:{p}')]+=deficit
    return {l:str(v) for l,v in zip(labels,y) if v}

def audit(d,certs):
    bounds={k:exact_check(d,k,v) for k,v in certs.items()}
    assert bounds['two']>52 and bounds['count']>15
    # Exact witness that these necessary conditions still do not decide H2.
    ss=[12703,12799,15607,15991,16381,20023,20479,24979,31249,31981,40903,41149,49957,49999,62497,160183,635149]
    xx=[int(p in ss) for p in d['P']]; assert set(ss)<=set(d['P'])
    assert all(sum(a*b for a,b in zip(row,xx))<=b for row,b in zip(d['rows'],d['rhs']))
    actual=d['B']*prod(F(p+1,p) for p in ss); upper=d['base']*prod(w for w,x in zip(d['w'],xx) if x)
    weight=98+sum(c*x for c,x in zip(d['costs']['two'],xx)); amin=weight+(2-weight)%4
    upper*= (1+F(1,2**amin))/(1+F(1,2**98))
    assert actual<2<upper
    return {'N':N,'M':M,'candidate_count':len(d['P']),'frontier_count':len(d['Q']),'minima_tests':d['tries'],'exact_prime_tests':d['pt'],'improved_minima':sum(d['L'][q]>d['old'][q] for q in d['Q']),'minima':d['L'],'constraints':len(d['rows']),'certificates':certs,'exact_lower_bounds':{k:str(v) for k,v in bounds.items()},'lower_bounds_approx':{k:float(v) for k,v in bounds.items()},'conditional_a_min':154,'conditional_ordinary_primes_min':49,'witness':{'additional_primes':ss,'finite_ratio':str(actual),'majorant':str(upper),'finite_ratio_approx':float(actual),'majorant_approx':float(upper),'minimum_a':amin,'is_actual_solution':False}}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--verify');a=p.parse_args();d=model();certs=json.load(open(a.verify))['certificates'] if a.verify else {k:solve(d,k) for k in d['costs']};print(json.dumps(audit(d,certs),indent=2))
