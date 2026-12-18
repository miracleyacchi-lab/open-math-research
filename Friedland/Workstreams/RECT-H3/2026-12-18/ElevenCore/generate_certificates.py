"""Untrusted certificate generator; Lean must check the resulting identities."""
import json
P = 1009
TYPES = [(1,3),(3,10),(2,7),(3,11),(1,4)]

def products(n,h,s):
    def take():
        nonlocal s
        s = s*48271 % 2147483647
        return s % P
    return [([take() for _ in range(8)],[take() for _ in range(n)])
            for _ in range(8*n-h)]

def matrix(n,h,m,k,diag):
    src=products(n,h,1)
    dst=src if diag else products(m,k,2001)
    cols=[(j,u,v) for j in range(len(src)) for u in range(8) for v in range(m)]
    rows=[]
    for s in range(len(src)):
        for X,Y in dst:
            rows.append([X[u]*Y[v]%P if j==s else 0 for j,u,v in cols])
    for s in range(len(src)):
        for w in range(m):
            rows.append([src[j][0][u] if j==s and v==w else 0 for j,u,v in cols])
    for s in range(len(src)):
        for i in range(8):
            rows.append([src[j][1][v] if diag and j==s and u==i else 0 for j,u,v in cols])
    for w in range(n):
        for i in range(6):
            for z in range(m):
                rows.append([src[j][0][i]*src[j][1][w]%P if u==i and v==z else 0 for j,u,v in cols])
    for w in range(n):
        for i in range(6,8):
            for q in range(8):
                for z in range(m):
                    rows.append([src[j][0][i]*src[j][1][w]%P if u==q and v==z else 0 for j,u,v in cols])
    return rows

def certificate(A):
    N=len(A[0])
    piv={}
    selected=[]
    for idx,row in enumerate(A):
        v=row[:]
        for i,w in sorted(piv.items()):
            a=v[i]
            if a: v=[(x-a*y)%P for x,y in zip(v,w)]
        i=next((i for i,x in enumerate(v) if x),None)
        if i is None: continue
        inv=pow(v[i],-1,P)
        piv[i]=[x*inv%P for x in v]
        selected.append(idx)
        if len(selected)==N: break
    assert len(selected)==N
    M=[A[r][:]+[int(i==j) for j in range(N)] for i,r in enumerate(selected)]
    for i in range(N):
        p=next(j for j in range(i,N) if M[j][i])
        M[i],M[p]=M[p],M[i]
        s=pow(M[i][i],-1,P)
        M[i]=[x*s%P for x in M[i]]
        for j in range(N):
            if j!=i and M[j][i]:
                a=M[j][i]
                M[j]=[(x-a*y)%P for x,y in zip(M[j],M[i])]
    assert all(M[i][j]==int(i==j) for i in range(N) for j in range(N))
    C=[r[N:] for r in M]
    assert all(sum(C[i][t]*A[selected[t]][j] for t in range(N))%P==int(i==j)
               for i in range(N) for j in range(N))
    return {"rows":selected,"inverse":C}

if __name__=="__main__":
    for i,(n,h) in enumerate(TYPES):
        for j,(m,k) in enumerate(TYPES):
            if abs(i-j)>1: continue
            for diag in ([False,True] if i==j else [False]):
                A=matrix(n,h,m,k,diag)
                cert=certificate(A)
                print(json.dumps({"type":[n,h,m,k,diag],**cert}),flush=True)
