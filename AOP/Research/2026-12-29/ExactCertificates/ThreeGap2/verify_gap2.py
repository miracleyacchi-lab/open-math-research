import json,sys
from pathlib import Path
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name(
    "AOP-2-Gap2-Exact-Raw-Factors-and-Pole-Regression.json")
E=json.loads(path.read_text(encoding="utf-8"))
F=E["F"]
assert F==1009
inv=[0]+[pow(x,-1,F) for x in range(1,F)]

def rr(A,n):
    M=[[v%F for v in u] for u in A]
    h=0; p=[]
    for j in range(n):
        k=next((k for k in range(h,len(M)) if M[k][j]),None)
        if k is None: continue
        M[h],M[k]=M[k],M[h]
        a=inv[M[h][j]]
        for s in range(j,n): M[h][s]=M[h][s]*a%F
        for k in range(len(M)):
            if k!=h and M[k][j]:
                v=M[k][j]
                for s in range(j,n): M[k][s]=(M[k][s]-v*M[h][s])%F
        p.append(j); h+=1
        if h==len(M): break
    return M,p
def rank(M,n): return len(rr(M,n)[1])
def ns(M,n):
    A,p=rr(M,n); W=[]
    for j in range(n):
        if j in p: continue
        v=[0]*n; v[j]=1
        for i,c in enumerate(p): v[c]=(-A[i][j])%F
        W.append(v)
    return W
def tensor(x,y): return [i*j%F for i in x for j in y]
def dot(x,y): return sum(i*j for i,j in zip(x,y))%F
def std(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def matmul(A,B): return [[dot(a,c) for c in zip(*B)] for a in A]
def op(T,d,v): return sum(matmul(T,[v[i*d:(i+1)*d] for i in range(3)]),[])
def combo(v,M): return [dot(v,c) for c in zip(*M)]

for item in E["bases"]:
    a,b,c=3,5,7
    r=item["r"]
    X=[]
    def T(x,y,z): return tensor(tensor(x,y),z)
    for x,y,z in item["marks"]:
        X.extend(T(u,y,z) for u in std(a))
        X.extend(T(x,v,z) for v in std(b))
        X.extend(T(x,y,w) for w in std(c))
    piv=rr(X,a*b*c)[1]
    assert piv==item["pivots"]
    assert len(piv)==item["rank"]==min(a*b*c,r*(a+b+c-2))
    print("actual base",a,b,c,r,len(piv))

for item in E["regressions"]:
    d,r=item["d"],item["r"]
    a=3
    P=[tensor(x,y) for x,y in item["marks"]]
    W=ns(P,a*d)
    assert rank(P,a*d)==item["radial"]==r and len(W)==item["normal"]
    result=[]; local=[]; evals=[]
    for entry in item["ops"]:
        T,U,t=entry["T"],entry["U"],entry["t"]
        assert rank(U,3)==3 and len(set(t))==3
        assert matmul(T,U)==[[v*t[j]%F for j,v in enumerate(u)] for u in U]
        if item["kind"]=="dual":
            Z=ns([[dot(w,op(T,d,p)) for w in W] for p in P],len(W))
            K=[combo(v,W) for v in Z]
            local.append(len(K))
            Q=[]
            for v in entry["vs"]:
                L=ns([[dot(v,f[i*d:(i+1)*d]) for f in K] for i in range(3)],len(K))
                if len(L)==1: Q.append(combo(L[0],K))
            evals.append(rank(Q,3*d))
            result.extend(K)
        else:
            Z=ns([[dot(w,op(T,d,p)) for p in P] for w in W],len(P))
            K=[combo(v,P) for v in Z]
            local.append(len(K))
            result.extend(op(T,d,op(T,d,k)) for k in K)
    assert local==item["local"] and evals==item["evalRank"]
    if item["kind"]=="dual":
        assert set(local)==set(evals)=={4}
        got=rank(result,3*d); wanted=len(W)
    else:
        assert set(local)=={1} and not evals
        got=rank(P+result,3*d); wanted=3*d
    assert got==item["span"]==wanted
    print(item["kind"],d,r,"local",set(local),
          "eval",set(evals),"span",got,wanted)
