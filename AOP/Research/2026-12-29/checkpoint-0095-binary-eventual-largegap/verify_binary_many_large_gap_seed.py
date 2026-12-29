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
    cases=json.load(open(inp))
    demand(len(cases)==10,"case count")
    for c in cases:
        if c["case"]=="k2tiny":
            pts=c["fullYMarks"];ww=c["WMarks"]
            demand(len(pts)==5 and len(ww)==3,"tiny shape")
            M=np.stack([pure_vec(v) for v in pts],axis=1)
            for i in range(5):
                A=np.concatenate([jacobian([2,2,2],[pts[i]]),M[:,[j for j in range(5) if j!=i]]],axis=1)
                r,d=c["activeCerts"][i];demand(r==8,"active goal");check(A,r,d,f"k2 tiny active {i}")
            f1,f2,fx=map(fiber,ww);C1=np.concatenate([M,f1],axis=1);C2=np.concatenate([M,f2],axis=1)
            A=np.block([[C1,np.zeros_like(C1),fx],[np.zeros_like(C2),C2,fx]])
            r,d=c["twoEmptyCert"];demand(r==16,"tiny empty goal");check(A,r,d,"k2 two empty cross-fiber")
        elif c["case"]=="purebase":
            k=c["k"];b=c["b"];d=[2]*k+[b];r=2**(k-1)+1
            demand(len(c["points"])==r and c["rank"]==r*(k+b),"pure goal")
            check(jacobian(d,c["points"]),c["rank"],c["det"],f"pure k={k} b={b}")
        elif c["case"]=="mixedbase":
            k=c["k"];n=c["n"];delta=c["delta"];alpha=c["alpha"];d=[2]*k+[n,n+delta];r=2**(k-1)*n+1
            demand(len(c["fullPoints"])==r and len(c["aFiberMarks"])==alpha,"mixed shape")
            A=jacobian(d,c["fullPoints"]);X=list(itertools.product(*(range(n) for n in d)));cols=[]
            for Q in c["aFiberMarks"]:
                demand(len(Q)==k+1 and all(len(v)==m and v[0]==1 for m,v in zip([2]*k+[n+delta],Q)),"fiber chart")
                for j in range(n):
                    cols.append([math.prod(Q[i][x[i]] for i in range(k))*Q[-1][x[-1]]*int(x[k]==j)%P for x in X])
            A=np.concatenate([A,np.array(cols,dtype=np.int64).T],axis=1)
            goal=r*(2*n+delta+k-1)+alpha*n
            demand(goal==c["rank"],"mixed target")
            check(A,goal,c["det"],f"mixed k={k} n={n} delta={delta} alpha={alpha}")
        else:raise ValueError("unknown case")
if __name__=="__main__":
    main(sys.argv[1])
