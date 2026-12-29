#!/usr/bin/env python3
"""Verify the literal pure and mixed integer point lists. Exact GF(101) arithmetic."""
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
def main(inp):
    allcases=json.load(open(inp))
    mixed=[c for c in allcases if "alpha" in c]
    cases=[c for c in allcases if "alpha" not in c]
    demand([(c["a"],c["alpha"]) for c in mixed]==[(2,2),(3,3)],"mixed coverage")
    for c in mixed:
        a=c["a"];alpha=c["alpha"];d=[2,2,2,a,a+4];N=math.prod(d);D=sum(d)-len(d)+1;r=4*a+1
        demand(c["dimensions"]==d and len(c["fullPoints"])==r and len(c["aFiberMarks"])==alpha,"mixed format")
        A=jacobian(d,c["fullPoints"])
        X=list(itertools.product(*(range(n) for n in d))); cols=[]
        for Q in c["aFiberMarks"]:
            demand(len(Q)==4 and all(len(v)==n and v[0]==1 for n,v in zip([2,2,2,a+4],Q)),"A fiber chart")
            for j in range(a):
                cols.append([math.prod(Q[i][x[i]] for i in range(3))*Q[3][x[4]]*int(x[3]==j)%P for x in X])
        A=np.concatenate([A,np.array(cols,dtype=np.int64).T],axis=1)
        rs,cs,det=rankminor(A)
        demand(len(rs)==r*D+alpha*a==c["rank"] and det==c["det"] and det!=0,"mixed rank/det")
        demand(minor_det(A[np.ix_(rs,cs)])==det,"mixed independent determinant replay")
        print(f"PASS mixed a={a} alpha={alpha}: rank {len(rs)}, det {det} mod {P}")
    demand([c["a"] for c in cases]==list(range(1,12)),"pure coverage")
    for c in cases:
        a=c["a"];d=[2,2,2,a,a+4];N=math.prod(d);D=sum(d)-len(d)+1
        s=N//D;t=(N+D-1)//D
        demand(c["dimensions"]==d and c["floor"]==s and c["ceil"]==t and len(c["points"])==t,"format")
        A=jacobian(d,c["points"])
        for kind,M,goal,key in (("lower",A[:,:s*D],s*D,"l"),("upper",A,N,"u")):
            r,cols,det=rankminor(M)
            demand(len(r)==goal==c[key+"r"] and det==c[key+"d"] and det!=0,"rank/det")
            demand(minor_det(M[np.ix_(r,cols)])==det,"independent determinant replay")
            print(f"PASS a={a} {kind}: rank {goal}, pivot minor det {det} mod {P}")
if __name__=="__main__":
    main(sys.argv[1])
