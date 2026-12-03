"""Global prefix relaxation for odd-e, 1951 core. Exact rational certification.
SciPy is used only to discover a candidate or dual; verification is rational.
"""
from fractions import Fraction as F
from math import prod,isqrt,gcd
import json,sys
from modular_tail_bound import P0,run,primes_to,log_interval
N=5_000_000; M=200_000_000; QL=10_000; U=96; V=48

def build():
    d=run(N,0); P=d['candidates']; Q=set(map(int,d['unknown_parent_minima'])); allowed=P0|set(P)
    ps=primes_to(isqrt(M)); qs=[p for p in ps if p<=QL]
    def factor(n):
        out={}
        for p in ps:
            if p*p>n:break
            while n%p==0:out[p]=out.get(p,0)+1;n//=p
        if n>1:out[n]=out.get(n,0)+1
        return out
    def prime(n):return n>=2 and all(n%p for p in ps if p*p<=n)
    def f(p):return F(p+1,p)
    def path(p):
        # p is 1 mod 3; if 2p-1 composite, next parent >= 8p-1.
        d=next((r for r in qs if (2*p-1)%r==0 and 2*p-1>r),None)
        s=(8 if d else 2)*p-1
        return f(p)*F(s+1,s-1)
    owned={3}|{q for p in P0 for q in factor(p+1) if q not in (2,5)}
    front=P0-owned; ch={p:set(factor(p+1))-{2,5} for p in P}
    t={}; tested=0; admissible=0
    for q in sorted(Q):
        # Parent of chosen path must exceed N. If >M its entire path <= (M+2)/M.
        best=F(M+2,M);k=max(1,(N+2+2*q-1)//(2*q));k+=(1-k)%3
        for k in range(k,(M+1)//(2*q)+1,3):
            p=2*q*k-1;tested+=1
            if not all(r in (2,5) or (r>q and v==1 and r%3==1 and (r>N or r in Q)) for r,v in factor(k).items()):continue
            if not prime(p):continue
            admissible+=1;best=max(best,path(p))
        t[q]=best
    T=F(0);scale=10**40
    def up(x):return F(-(-x.numerator*scale//x.denominator),scale)
    for v in range(V+1):
        for u in range(1,U+1):
            m=2**u*5**v;p=m-1
            if p<=N or (u+v)%2!=1:continue
            if (v>0 and gcd(u,v)>1) or (v==0 and not prime(u)):continue
            if any(p%q==0 for q in qs):continue
            T+=up(path(p)-1)
    T+=up(F(2*(N+2),N)*(F(5,4*2**U)+F(1,4*5**V)))
    B=prod(f(p) for p in P0);base=B*prod(t[q] for q in front)/(1-T)*(1+F(1,2**98))*(1+F(1,5**41))
    w=[f(p)*t[p]/prod(t[q] for q in ch[p]) for p in P]
    ix={p:i for i,p in enumerate(P)};rows=[];rhs=[];labels=[]
    def add(label,row,b):labels.append(label);rows.append(row);rhs.append(b)
    for q in sorted(Q):
        row=[int(q in ch[p]) for p in P]
        if sum(row)>1:add(f'owner:{q}',row,1)
    for p in P:
        for q in sorted(ch[p]&set(P)):
            row=[0]*len(P);row[ix[p]]=1;row[ix[q]]=-1;add(f'closure:{p}:{q}',row,0)
    # Every real prefix has finite abundance <2. Use lower log estimates.
    H=10**18
    lower=[F(log_interval(f(p))[0],H) for p in P]
    upper=[F(log_interval(v)[1],H) for v in w]
    add('finite_abundance',lower,F(log_interval(2/B)[1],H))
    # Prior exact exclusion applies only to that exact 50-prime prefix.
    excluded={12703,12799,15607,15991,16381,20023,20479,24979,31249,31981,40903,41149,49957,49999,62497,160183,635149}
    assert excluded<=set(P)
    add('prior_exact_prefix_exclusion',[1 if p in excluded else -1 for p in P],len(excluded)-1)
    return locals()

def main():
    import numpy as np
    from scipy.optimize import linprog,milp,Bounds,LinearConstraint
    d=build();P,rows,rhs,upper,base,B,w=(d[k] for k in ('P','rows','rhs','upper','base','B','w'))
    A=np.array(rows,dtype=float);b=np.array(rhs,dtype=float);c=np.array(upper,dtype=float)
    # Certified rational dual upper from LP: for x in [0,1], y>=0,
    # c*x <= y*b + sum max(c_i-(A^T y)_i,0).
    lp=linprog(-c,A_ub=A,b_ub=b,bounds=(0,1),method='highs');assert lp.success
    y=[max(F(0),F(round(-v*10**12),10**12)) for v in lp.ineqlin.marginals]
    dual=sum(v*r for v,r in zip(y,rhs))+sum(max(F(0),ci-sum(v*row[i] for v,row in zip(y,rows))) for i,ci in enumerate(upper))
    target=F(log_interval(2/base)[0],d['H'])
    opt=milp(-c,integrality=np.ones(len(P)),bounds=Bounds(0,1),constraints=LinearConstraint(A,-np.inf,b),options={'time_limit':20,'mip_rel_gap':0})
    x=[int(v>0.5) for v in opt.x];chosen=[p for p,v in zip(P,x) if v]
    assert all(sum(a*v for a,v in zip(row,x))<=r for row,r in zip(rows,rhs))
    actual=B*prod(F(p+1,p) for p in chosen);ub=base*prod(v for v,z in zip(w,x) if z)
    # Additional necessary abundance row: upper log coefficients >= lower target.
    rows=rows+[[-v for v in upper]];rhs=rhs+[-target];labels=d['labels']+['abundance_required']
    A2=np.array(rows,dtype=float);b2=np.array(rhs,dtype=float)
    costs={'two':[d['factor'](p+1).get(2,0) for p in P],'count':[1]*len(P)}; lower_certs={}
    for kind,cost in costs.items():
        sl=linprog(cost,A_ub=A2,b_ub=b2,bounds=(0,1),method='highs');assert sl.success
        yy=[max(F(0),F(round(-v*10**12),10**12)) for v in sl.ineqlin.marginals]
        # c*x >= -y*b + sum min(c_i+(A^Ty)_i,0), 0<=x<=1.
        lb=-sum(v*r for v,r in zip(yy,rhs))+sum(min(F(0),ci+sum(v*row[i] for v,row in zip(yy,rows))) for i,ci in enumerate(cost))
        lower_certs[kind]=dict(bound=str(lb),approx=float(lb),multipliers={k:str(v) for k,v in zip(labels,yy) if v})
    print(json.dumps(dict(lower_certs=lower_certs,tested=d['tested'],admissible=d['admissible'],candidate_count=len(P),constraints=len(rows),tail=str(d['T']),base=str(base),dual=str(dual),target=str(target),dual_closes=dual<target,dual_margin_scaled=float(target-dual),dual_multipliers={k:str(v) for k,v in zip(d['labels'],y) if v},milp_status=int(opt.status),chosen=chosen,finite_ratio=float(actual),majorant=float(ub),finite_ratio_exact=str(actual),majorant_exact=str(ub),witness_survives=actual<2<=ub),indent=2))
if __name__=='__main__':main()
