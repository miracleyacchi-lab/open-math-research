#!/usr/bin/env python3
"""Exact modular controls for the saturated one-probe normal-batch lemma.

The normal constraints here are formed literally from actual rank-one pairs.
Finite controls support, but do not replace, the arbitrary-dimensional proof.
"""
import json
from pathlib import Path
import numpy as np

def rref(mat, p):
    a=np.asarray(mat,dtype=np.int64).copy()%p
    rr=0; piv=[]
    for j in range(a.shape[1]):
        inds=np.flatnonzero(a[rr:,j])
        if not len(inds): continue
        k=rr+int(inds[0]); a[[rr,k]]=a[[k,rr]]
        a[rr]=a[rr]*pow(int(a[rr,j]),-1,p)%p
        coeff=a[:,j].copy(); coeff[rr]=0
        a=(a-coeff[:,None]*a[rr][None,:])%p
        piv.append(j); rr+=1
        if rr==a.shape[0]: break
    return a,piv

def rank(a,p): return len(rref(a,p)[1])

def nullspace(a,p):
    r,piv=rref(a,p); free=[j for j in range(r.shape[1]) if j not in piv]
    k=np.zeros((r.shape[1],len(free)),dtype=np.int64)
    for j,c in enumerate(free):
        k[c,j]=1
        for row,col in enumerate(piv): k[col,j]=-r[row,c]%p
    return k

def actual_case(a,d,h,p,seed):
    count=(a-1)*(d-1)+1-h
    rng=np.random.default_rng(seed)
    x=rng.integers(1,p,(count,a)); z=rng.integers(1,p,(count,d))
    x0=rng.integers(1,p,a)
    normals=[]; evaluations=[]
    for i in range(count):
        rows=[np.kron(x[j],z[j])%p for j in range(count)]
        rows.extend(np.kron(x[i],e) for e in np.eye(d,dtype=np.int64))
        rows.extend(np.kron(e,z[i]) for e in np.eye(a,dtype=np.int64))
        k=nullspace(rows,p)
        if k.shape[1]!=h: return None
        ev=(np.kron(x0[None,:],np.eye(d,dtype=np.int64))@k)%p
        normals.append(k); evaluations.append(ev)
    critical=(d+h-1)//h
    sizes=sorted(set([1,max(1,critical-1),critical,min(count,critical+1)]))
    checks=[]
    exception=(a,d,h)==(3,3,1)
    for s in sizes:
        if s>count: continue
        got=rank(np.hstack(evaluations[:s]),p)
        expect=min(s*h,2 if exception else d)
        if got!=expect: return None
        checks.append({'labels':s,'actual_rank':got,'expected':expect})
    return {'a':a,'d':d,'h':h,'marks':count,'prime':p,'seed':seed,
            'normal_dimensions':[int(k.shape[1]) for k in normals],
            'checks':checks,'exception':exception}

def cut_odd_fixture(d,h,p,seed):
    s=(d+h-1)//h
    assert s%2==1 and s>=3 and h>=2 and (s-1)*h<d<=s*h
    rng=np.random.default_rng(seed)
    vals=rng.choice(np.arange(2,p//3),size=d,replace=False).astype(np.int64)
    g0=(s-1)//2; extra=s
    w=np.zeros(d,dtype=np.int64); u=np.zeros((h,d),dtype=np.int64)
    w[g0:s]=1;u[0,g0:s]=1
    groups=[]; rem=d-s-1; start=s+1
    for layer in range(1,h):
        j=min(s-1 if layer==1 else s,rem)
        groups.append(list(range(start,start+j)))
        u[layer,start:start+j]=1;w[start:start+j]=2*vals[start:start+j]%p
        rem-=j;start+=j
    assert rem==0
    selected=[(0,i) for i in range(s)]
    for layer,group in enumerate(groups,1):
        n=len(group)+(1 if layer==1 else 0)
        selected.extend((layer,i) for i in range(n))
    assert len(selected)==d
    km=np.zeros((d,d),dtype=np.int64)
    for i in range(d):
        for j in range(d):
            if i!=j: km[i,j]=(int(vals[i]*w[j]-vals[j]*w[i])*pow(int(vals[j]-vals[i])%p,-1,p))%p
    def matrix(uu):
        return np.array([km[i]*(uu[layer]-uu[layer,i])%p for layer,i in selected],dtype=np.int64)
    base=matrix(u); base_rank=rank(base,p)
    if base_rank!=d-1:return None
    s0=g0; pert=u.copy();pert[1,s0]=1
    derivative=(matrix(pert)-base)%p
    left=nullspace(base.T,p)[:,0];right=nullspace(base,p)[:,0]
    coefficient=int(left@derivative@right)%p
    if not coefficient:return None
    epsilon=next((e for e in range(1,20) if rank((base+e*derivative)%p,p)==d),None)
    if epsilon is None:return None
    return {'d':d,'h':h,'s':s,'prime':p,'seed':seed,'nodes':vals.tolist(),
            'layer_column_counts':[len(g) for g in groups],
            'base_rank':base_rank,'left_derivative_right':coefficient,
            'epsilon':epsilon,'perturbed_rank':d}

def main():
    actual=[]; retries=[]; fixtures=[]
    configs=[(a,d,h) for a in (3,4) for d in range(2,12) for h in range(1,d)]
    for prime in (1009,1013):
        for a,d,h in configs:
            seed=900000+prime+1000*a+100*d+h
            record=None
            for attempt in range(8):
                record=actual_case(a,d,h,prime,seed+attempt)
                if record is not None: break
                retries.append({'kind':'actual','a':a,'d':d,'h':h,'prime':prime,'seed':seed+attempt})
            assert record is not None,(a,d,h,prime)
            actual.append(record)
        for d,h in [(5,2),(7,3),(8,3),(9,4),(11,4),(13,3),(13,5),(17,4),(19,4),(23,5)]:
            s=(d+h-1)//h
            if s%2==0:continue
            seed=700000+prime+100*d+h
            record=None
            for attempt in range(8):
                record=cut_odd_fixture(d,h,prime,seed+attempt)
                if record is not None:break
                retries.append({'kind':'cut_odd','d':d,'h':h,'prime':prime,'seed':seed+attempt})
            assert record is not None,(d,h,prime)
            fixtures.append(record)
    out={'status':'PASS','primes':[1009,1013],
         'literal_normal_systems':len(actual),
         'literal_batch_ranks':sum(len(r['checks']) for r in actual),
         'cut_odd_derivative_fixtures':len(fixtures),'retries':retries,
         'actual':actual,'cut_odd':fixtures,
         'scope':'Exact finite controls only. Infinite statement proved in NORMAL_BATCH_SATURATION.md.'}
    Path(__file__).with_name('NORMAL_BATCH_CHECKS.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('actual','cut_odd')},indent=2))

if __name__=='__main__':main()
