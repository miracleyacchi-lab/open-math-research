import json,sys
from pathlib import Path
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name(
    "AOP-2-A3-MultiMonomial-Fourier-Exact-Certificates.json")
D=json.loads(path.read_text(encoding="utf-8"))
p=D["prime"]
inv=[0]+[pow(v,-1,p) for v in range(1,p)]
def pivots(M,n):
    h=0; cols=[]
    for j in range(n):
        k=next((k for k in range(h,len(M)) if M[k][j]),None)
        if k is None: continue
        M[h],M[k]=M[k],M[h]
        w=inv[M[h][j]]
        for s in range(j,n): M[h][s]=M[h][s]*w%p
        for k in range(h+1,len(M)):
            if M[k][j]:
                w=M[k][j]
                for s in range(j,n): M[k][s]=(M[k][s]-w*M[h][s])%p
        h+=1; cols.append(j)
        if h==len(M): break
    return cols
for C in D["certs"]:
    b,c,r=C["b"],C["c"],C["r"]
    E,F=set(C["E"]),set(C["F"])
    alpha=C["coeff"]
    G=[[] for _ in range(r)]; out=[]
    for i in range(r):
        for j in range(r):
            if i in E and j in F: G[(i+j)%r].append((i,j))
            else: out.append((i,j))
    assert all(G)
    cols=[(L[0],q) for L in G for q in L[1:]]
    def coeff(u,v,q):
        x=(u-q[0])%r; y=(v-q[1])%r
        return alpha[x+y+1] if x+y<=r-2 else 0
    M=[[(coeff(u,v,q)-coeff(u,v,h))%p for h,q in cols] for u,v in out]
    assert len(M)==C["rows"] and len(cols)==C["cols"]
    found=pivots(M,len(cols))
    assert found==C["pivots"]
    corank=len(cols)-len(found)
    assert corank==C["corank"]==max(0,3*b*c-r*(b+c+1))
    print(3,b,c,r,corank)
