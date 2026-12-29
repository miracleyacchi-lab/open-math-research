#!/usr/bin/env python3
"""Verify the literal pure and mixed seed data for general high-gap results. Exact GF(101) arithmetic."""
import sys,json,itertools,math,numpy as np
P=101
def demand(b,msg):
    if not b: raise ValueError(msg)
def jacobian(d,pts):
    # Rows are product coordinates; columns are radial plus affine chart derivatives.
    X=list(itertools.product(*(range(n) for n in d)))
    derivs=[None]+[(i,j) for i,n in enumerate(d) for j in range(1,n)]
    cols=[]
    for point in pts:
        demand(len(point)==len(d) and all(len(v)==n and v[0]==1 for n,v in zip(d,point)),"chart")
        for de in derivs:
            c=[]
            for x in X:
                c.append(math.prod((int(x[i]==de[1]) if de is not None and i==de[0] else point[i][x[i]]) for i in range(len(d)))%P)
            cols.append(c)
    return np.array(cols,dtype=np.int64).T
def rankminor(A):
    # Complete row elimination from original entries; pivot minor determinant in pivot-row order.
    B=A.copy()%P; r=0; det=1; usedRows=list(range(B.shape[0]));usedCols=[]
    for j in range(B.shape[1]):
        opts=np.flatnonzero(B[r:,j])
        if opts.size==0:continue
        k=r+int(opts[0]);B[[r,k]]=B[[k,r]];usedRows[r],usedRows[k]=usedRows[k],usedRows[r]
        v=int(B[r,j]);det=det*v%P;B[r]=B[r]*pow(v,-1,P)%P
        B[r+1:]=(B[r+1:]-B[r+1:,j:j+1]*B[r])%P
        usedCols.append(j);r+=1
        if r==B.shape[0]:break
    return usedRows[:r],usedCols,det
def minor_det(A):
    # Verify the selected original square minor separately by transposed pivot elimination.
    B=A.T.copy()%P;d=1
    for j in range(B.shape[0]):
        candidates=np.flatnonzero(B[j:,j])
        demand(candidates.size>0,"minor singular")
        k=j+int(candidates[0])
        if k!=j:B[[j,k]]=B[[k,j]];d=-d%P
        v=int(B[j,j]);d=d*v%P;B[j]=B[j]*pow(v,-1,P)%P
        B[j+1:]=(B[j+1:]-B[j+1:,j:j+1]*B[j])%P
    return d
def check(A,goal,det,label):
    rows,cols,obt=rankminor(A)
    demand(len(rows)==goal and obt==det and det!=0,label+" rank/det")
    demand(minor_det(A[np.ix_(rows,cols)])==det,label+" original minor determinant")
    print(f"PASS {label}: rank {goal}, determinant {det} mod {P}")
def pure_vec(vs):
    return np.array([math.prod(vs[i][x] for i,x in enumerate(X))%P for X in itertools.product(*(range(len(v)) for v in vs))],dtype=np.int64)
def fiber(w):
    return np.stack([pure_vec(w+[[1,0]]),pure_vec(w+[[0,1]])],axis=1)
def main(inp):
    c=json.load(open(inp));k=c["k"];n=c["n"];delta=c["delta"];alpha=c["alpha"];d=[2]*k+[n,n+delta];r=2**(k-1)*n-1
    demand((k,n,delta,alpha)==(5,2,4,10) and len(c["fullPoints"])==r and len(c["aFiberMarks"])==alpha,"mixed format")
    A=jacobian(d,c["fullPoints"]);X=list(itertools.product(*(range(n) for n in d)));cols=[]
    for Q in c["aFiberMarks"]:
        demand(len(Q)==k+1 and all(len(v)==m and v[0]==1 for m,v in zip([2]*k+[n+delta],Q)),"fiber chart")
        for j in range(n):
            cols.append([math.prod(Q[i][x[i]] for i in range(k))*Q[-1][x[-1]]*int(x[k]==j)%P for x in X])
    A=np.concatenate([A,np.array(cols,dtype=np.int64).T],axis=1)
    demand(A.shape==(384,392) and c["rank"]==384,"matrix dimensions")
    check(A,384,c["det"],"low-gap dual base k=5 n=2")
if __name__=="__main__":
    main(sys.argv[1])
