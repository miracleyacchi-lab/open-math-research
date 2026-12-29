import json,sys
from pathlib import Path
E=json.loads((Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name(
 "AOP-2-A3-Robust-Wedge-Pole-Raw-Certificates.json")).read_text())
F=E["prime"]; assert F==1009
inv=[0]+[pow(i,-1,F) for i in range(1,F)]
def mod(i): return i%F
def tr(A): return [list(x) for x in zip(*A)]
def dot(a,b): return sum(x*y for x,y in zip(a,b))%F
def mm(A,B): return [[dot(a,b) for b in tr(B)] for a in A]
def mv(A,v): return [dot(a,v) for a in A]
def I(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def diag(v): return [[v[i] if i==j else 0 for j in range(len(v))] for i in range(len(v))]
def tensor(a,b): return [x*y%F for x in a for y in b]
def outer(a,b): return [[x*y%F for y in b] for x in a]
def add(A,B): return [[(x+y)%F for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(t,A): return [[t*x%F for x in a] for a in A]
def rr(A,n):
    R=[[x%F for x in a] for a in A]; p=[]; h=0
    for j in range(n):
        k=next((k for k in range(h,len(R)) if R[k][j]),None)
        if k is None: continue
        R[h],R[k]=R[k],R[h]
        u=inv[R[h][j]]
        for s in range(j,n): R[h][s]=R[h][s]*u%F
        for k in range(len(R)):
            if k!=h and R[k][j]:
                v=R[k][j]
                for s in range(j,n): R[k][s]=(R[k][s]-v*R[h][s])%F
        p.append(j); h+=1
        if h==len(R): break
    return R,p
def rk(A,n): return len(rr(A,n)[1])
def iv(A):
    n=len(A); R,p=rr([a+b for a,b in zip(A,I(n))],2*n)
    assert p==list(range(n))
    return [a[n:] for a in R]
def ns(A,n):
    R,p=rr(A,n); X=[]
    for j in range(n):
        if j in p: continue
        v=[0]*n; v[j]=1
        for i,k in enumerate(p): v[k]=-R[i][j]%F
        X.append(v)
    return X
def solve(A,b):
    n=len(A[0]); R,p=rr([a+[t] for a,t in zip(A,b)],n+1)
    assert n not in p
    v=[0]*n
    for i,k in enumerate(p): v[k]=R[i][n]
    assert mv(A,v)==b
    return v
def det(A):
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))%F
z=[[1,0],[0,1],[1,1]]
Z=[[(u[0]*v[1]-u[1]*v[0])%F for v in z] for u in z]
def M(T): return [[t*u%F for t,u in zip(a,b)] for a,b in zip(T,Z)]
def loc(T,P): return M(mm(mm(iv(P),T),P))
def pi(A): return [(u[0]*v[1]-u[1]*v[0])%F for u,v in zip(z,A)]
def mkS(p): return [[x*s%F for x in v] for v,s in zip(z,p)]
def cyclic(T): return any(rk([v,mv(T,v),mv(mm(T,T),v)],3)==3 for v in I(3))
def grad(T,P):
    # det M(T+tE_ij) cubic; exact interpolation gives its derivative at zero
    ans=[]
    for i in range(3):
        for j in range(3):
            U=[[int(r==i and s==j) for s in range(3)] for r in range(3)]
            def f(v): return det(loc(add(T,sc(v,U)),P))
            ans.append((8*(f(1)-f(-1))-(f(2)-f(-2)))*inv[12]%F)
    return ans

P=E["pair"]["P"]; Pi=iv(P); W=[]
for S in E["pair"]["samples"]:
    g,h=S["g"],S["h"]
    T=mm(iv(diag(g)),mm(mm(tr(Pi),diag(h)),Pi))
    assert T==S["T"] and cyclic(T)
    A=loc(T,I(3)); B=loc(T,P)
    ka=ns(A,3); kb=ns(B,3)
    assert len(ka)==len(kb)==1 and det(A)==det(B)==0
    assert ka[0]==S["ka"] and kb[0]==S["kb"]
    J=[grad(T,I(3)),grad(T,P)]
    assert J==S["grad"] and rk(J,9)==2
    w1=mv(loc(mm(T,T),I(3)),ka[0]); w2=mv(loc(mm(T,T),P),kb[0])
    assert w1==S["w1"] and w2==S["w2"]
    q=tensor(w1,w2)
    assert q==S["vec"]
    W.append(q)
assert rk(W,9)==9
print("Rational true pair simultaneous-pole wedge rank 9")

data=E["single"]["data"]
for d in data:
    assert d["Uinv"]==iv(d["U"]) and d["a"]==tr(d["U"])[:2]
def H(d,lam):
    return add(sc(lam[0],outer(d["a"][0],d["w"][0])),
               sc(lam[1],outer(d["a"][1],d["w"][1])))
W=[]
for S in E["single"]["samples"]:
    g,sym=S["g"],S["sym"]
    assert sym==tr(sym)
    T=mm(iv(diag(g)),sym); T2=mm(T,T); A=M(T)
    assert T==S["T"] and cyclic(T) and det(A)==0
    assert all(T[i][j] for i in range(3) for j in range(3) if i!=j)
    right,left=ns(A,3),ns(tr(A),3)
    assert len(right)==len(left)==1
    params=[]; cs=[]
    for d in data:
        G=mm(mm(d["Uinv"],T),d["U"])
        lam=[-G[2][1]%F,G[2][0]]
        assert any(lam)
        v=mv(d["U"],lam+[0])
        tv=mv(d["Uinv"],mv(T,v)); v2=mv(d["Uinv"],mv(T2,v))
        assert tv[2]==0 and v2[2]
        rhs=pi(add(H(d,tv[:2]),sc(-1,mm(T,H(d,lam)))))
        params.append(dict(lam=lam,v=v,tv=tv,v2=v2,rhs=rhs))
        cs.append(dot(left[0],rhs))
    assert params==S["params"] and cs==S["cs"] and any(cs)
    h=[-cs[1]%F,cs[0]]
    rhs=[sum(h[k]*params[k]["rhs"][i] for k in range(2))%F for i in range(3)]
    part=solve(A,rhs)
    assert part==S["part"]
    X=mkS(part); remove=[[0,0] for _ in range(3)]; residual=[0,0]
    for k in range(2):
        X=add(X,sc(h[k],H(data[k],params[k]["lam"])))
        residual[k]=h[k]*params[k]["v2"][2]%F
        remove=add(remove,sc(h[k],H(data[k],params[k]["v2"][:2])))
    q=pi(add(mm(T2,X),sc(-1,remove)))
    w=mv(M(T2),right[0])
    wedge=tensor(w,residual)+[(w[i]*q[j]-w[j]*q[i])%F for i,j in [(0,1),(0,2),(1,2)]]
    assert q==S["q"] and w==S["w"] and residual==S["residual"] and wedge==S["wedge"]
    W.append(wedge)
assert rk(W,9)==9
print("Rational true single-pole projected wedge rank 9")
