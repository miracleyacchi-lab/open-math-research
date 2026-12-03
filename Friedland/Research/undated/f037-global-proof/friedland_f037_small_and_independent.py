#!/usr/bin/env python3
"""Additional exact checks; reads literal F037 factors, uses another prime.
The infinite induction is independent of the small-format exceptions.
"""
import hashlib,json
from pathlib import Path
import numpy as np
from friedland_f037_extension import rankmod,kernel,draw,residual,original,hash_matrix
HERE=Path(__file__).resolve().parent
for record in json.loads((HERE/'F037_extension_certificates_GF1009.json').read_text()):
    p=1013;iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    a,n,m,b,r=(record[v] for v in ('a','n','m','b','r'))
    x,z,xx,yy,gx,gy=[np.array(record[v],dtype=np.int64) for v in ('marked_x','marked_z','base_dummy_x','base_dummy_y','growth_dummy_x','growth_dummy_y')]
    W=(x[:,:,None]*z[:,None,:]).reshape(m,a*n)%p
    U,rr=kernel(W,p);d=a*n-m;assert rr==m
    V=U.reshape(a,n,d);Ns=[]
    for j in range(m):
        C=np.concatenate([np.einsum('i,ikq->kq',x[j],V),np.einsum('k,ikq->iq',z[j],V)],axis=0)%p
        N,_=kernel(C,p);Ns.append(U@N%p)
    R=residual(a,n,Ns+[U]*(b-m),xx,yy,p)
    G=residual(a,n,[U]*6,gx,gy,p)
    rb=rankmod(R,p,iv);rg=rankmod(G,p,iv)
    assert rb==R.shape[1] and rg==G.shape[1]
    print('LITERAL_CROSS_PRIME',a,n,m,b,r,p,R.shape,rb,G.shape,rg,flush=True)

p=1009;iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
small=[]
for a,b,c,r in [(5,6,18,20),(5,9,24,30)]:
    for attempt in range(1,21):
        seed=f'SMALL:{a}:{b}:{c}:{r}:{attempt}'
        x,y=draw(a,b,r,seed,p);z,_=draw(c,0,r,seed+':z',p)
        J=original(a,b,c,x,y,z,p);rk=rankmod(J,p,iv)
        if rk==a*b*c:break
    else:raise AssertionError((a,b,c,r,rk))
    print('SMALL_ORIGINAL',a,b,c,r,p,J.shape,rk,attempt,hash_matrix(J),flush=True)
    small.append(dict(a=a,b=b,c=c,r=r,p=p,attempt=attempt,x=x.tolist(),y=y.tolist(),z=z.tolist(),sha256=hash_matrix(J)))
path=HERE/'F037_small_certificates_GF1009.json';path.write_text(json.dumps(small,sort_keys=True,separators=(',',':'))+'\n');print('SAVED',path,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
