#!/usr/bin/env python3
"""Exact literal projected-Jacobian audit of the width-one border witness."""
from pathlib import Path
import hashlib,json
import numpy as np
from verify_schur import literal_rows,rref

HERE=Path(__file__).resolve().parent
OUT=HERE/'width_one_checks';OUT.mkdir(exist_ok=True)

def one(a,m,p,remove_first=False):
    s=(a-1)//2;l=s+1;u=s//2;v=s-u;n=m+1
    extras=[]
    for j in range(l):
        x=np.eye(a,dtype=np.int64)[j]
        y=np.zeros(n,dtype=np.int64);z=y.copy();y[0]=z[0]=1
        if 1<=j<=u:z[j]=1
        if j>u:y[j-u]=1
        extras.append((x,y,z))
    old=[]
    for i in range(l,a):
        for j in range(m-u):
            x=np.eye(a,dtype=np.int64)[i]
            y=np.zeros(n,dtype=np.int64);z=y.copy()
            z[1+u+j]=1;y[1+v+j%(m-v)]=1
            old.append((x,y,z))
    if remove_first:old=old[1:]
    indexes=np.arange(a*n*n).reshape(a,n,n)
    border=np.concatenate((indexes[:,0,:].reshape(-1),indexes[:,1:,0].reshape(-1)))
    rows=[]
    for f in old:rows.extend(literal_rows(*f,a,n,False,[0]))
    for f in extras:rows.extend(literal_rows(*f,a,n,True,range(n)))
    mat=np.array(rows,dtype=np.int64)[:,border]%p
    rank=len(rref(mat,p)[1]);target=a*(2*m+1)
    if remove_first:assert a==9 and rank==target-2
    else:assert rank==target
    result=dict(a=a,m=m,p=p,s=s,l=l,u=u,v=v,old_count=len(old),
                sufficient_budget=s*(m-u),rank=rank,target=target,
                negative_control=remove_first,
                old_factors=[[z.tolist() for z in f] for f in old],
                extra_factors=[[z.tolist() for z in f] for f in extras])
    name=f'a{a}_m{m}_p{p}'+('_removed_point' if remove_first else '')+'.json'
    raw=json.dumps(result,separators=(',',':'))+'\n';(OUT/name).write_text(raw)
    short={k:result[k] for k in ('a','m','p','old_count','sufficient_budget','rank','target','negative_control')}
    short.update(file=name,sha256=hashlib.sha256(raw.encode()).hexdigest())
    print(json.dumps(short),flush=True);return short

if __name__=='__main__':
    result=[]
    for p in (1009,1013):
        for a in (7,9,11,13,17):
            result.append(one(a,a,p))
        result.append(one(9,9,p,True))
    (OUT/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print('ALL_WIDTH_ONE_BORDER_CHECKS_PASS',len(result),flush=True)
