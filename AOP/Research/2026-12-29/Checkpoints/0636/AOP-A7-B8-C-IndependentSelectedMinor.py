#!/usr/bin/env python3
import numpy as np, json, glob, sys, time, os
P=251
def minor(raw, rows, cols):
    a,b,c=raw['a'],raw['b'],raw['c']
    D=a+b+c-2
    rows=np.asarray(rows,dtype=np.int64)
    cols=np.asarray(cols,dtype=np.int64)
    assert len(set(rows.tolist()))==len(rows) and len(set(cols.tolist()))==len(cols)
    assert rows.min()>=0 and rows.max()<a*b*c
    assert cols.min()>=0 and cols.max()<len(raw['marks'])*D
    I=rows//(b*c); J=(rows//c)%b; K=rows%c
    A=np.empty((len(rows),len(cols)),dtype=np.float64)
    for t,j in enumerate(cols):
        mark=raw['marks'][int(j//D)]; u=int(j%D)
        x,y,z=(np.asarray(mark[k],dtype=np.int64) for k in ('x','y','z'))
        assert x[0]==y[0]==z[0]==1
        if u==0: v=x[I]*y[J]*z[K]
        elif u<a: v=(I==u)*y[J]*z[K]
        elif u<a+b-1: v=(J==u-a+1)*x[I]*z[K]
        else: v=(K==u-a-b+2)*x[I]*y[J]
        A[:,t]=v%P
    return A
def det_block(A,B=48):
    out=1
    while A.shape[0]:
        k=min(B,A.shape[0]); W=A[:k,:k].copy()
        # Exact modular inverse of the selected leading square, including determinant.
        V=np.concatenate([W,np.eye(k,dtype=np.float64)],axis=1)
        for j in range(k):
            candidates=np.flatnonzero(V[j:,j])
            if not len(candidates): return 0
            i=j+int(candidates[0])
            if i!=j: V[[i,j]]=V[[j,i]];out=(-out)%P
            pivot=int(V[j,j]);out=out*pivot%P
            V[j,:]=np.remainder(V[j,:]*pow(pivot,-1,P),P)
            f=V[:,j].copy();f[j]=0
            V=np.remainder(V-f[:,None]*V[j,:],P)
        if len(A)==k:break
        # FP64 matrix multiplication exact: all entries integers <251,
        # inner dimension <=48, so products/sums <=3,000,000<2^53.
        B_inv=V[:,k:]
        assert np.array_equal(V[:,:k],np.eye(k))
        X=np.remainder(B_inv@A[:k,k:],P)
        A=np.remainder(A[k:,k:]-A[k:,:k]@X,P)
    return out
for f in sorted(glob.glob(os.path.join(os.path.dirname(__file__),'AOP-A7-B8-C*-PlateauMin-ActualFloorGF251.json')),key=lambda x:int(x.split('-C')[-1].split('-')[0])):
    data=json.load(open(f));raw=data['raw'];a,b,c=raw['a'],raw['b'],raw['c'];D=a+b+c-2;N=a*b*c
    assert (a,b)==(7,8) and (data['N'],data['D'],data['lo'],data['hi'])==(N,D,N//D,(N+D-1)//D)
    for sign,z in data['targets'].items():
        assert sign=='lower'
        expected=data['lo']*D
        assert z['rank']==expected==len(z['rowIndices'])==len(z['colIndices'])
        assert max(z['colIndices'])<data['lo']*D
        start=time.time();A=minor(raw,z['rowIndices'],z['colIndices']);det=det_block(A)
        assert det!=0 and det==z['pivotProduct'],(c,det,z['pivotProduct'])
        print(json.dumps({'c':c,'rank':expected,'det':det,'seconds':round(time.time()-start,3)}),flush=True)
