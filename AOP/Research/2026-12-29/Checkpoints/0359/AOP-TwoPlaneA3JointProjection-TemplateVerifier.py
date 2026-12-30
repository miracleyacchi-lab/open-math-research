# Actual coordinate BC projected A3 two-plane mixed templates.
# All arithmetic exact mod prime1009. Owner A-vectors restricted to
# L1=span(e0,e1), L2=span(e0,e2); three actual owners per plane.
# Deterministic seeds from JS finite-field checking. One offdiag seed
# deficient by1 is preserved; second actual witness full. No other format sweep.
P=1009
N=108
def run(diag,seed):
    state=seed
    def rnd():
        nonlocal state
        state=(1664525*state+1013904223)&0xffffffff
        return state%1008+1
    def basis(n,i):return [int(i==j) for j in range(n)]
    def av():
        return [[rnd(),rnd(),0] if i<3 else [rnd(),0,rnd()] for i in range(6)]
    def vec(n):return [rnd() for _ in range(n)]
    X=av(); Y=X if diag else av()
    cols=[]
    def add(a,b,c):
        cols.append([a[i]*b[j]*c[k]%P for i in range(3) for j in range(6) for k in range(6)])
    ea=[basis(3,i) for i in range(3)]
    if diag:
        for i in range(6):
            for e in ea:add(e,basis(6,i),basis(6,i))
            for j in range(6):
                if i!=j:
                    add(X[i],basis(6,j),basis(6,i))
                    add(X[i],basis(6,i),basis(6,j))
    else:
        for i in range(6):
            for j in range(6):
                add(X[i],basis(6,i),basis(6,j))
                add(Y[j],basis(6,i),basis(6,j))
    for _ in range(10 if diag else 12):
        b,c=vec(6),vec(6)
        for e in ea:add(e,b,c)
    piv=[None]*N;R=0
    for v in cols:
        for j in range(N):
            a=v[j]
            if not a:continue
            if piv[j] is not None:
                v=[v[k] if k<j else (v[k]-a*piv[j][k])%P for k in range(N)]
            else:
                z=pow(a,P-2,P)
                piv[j]=[v[k] if k<j else v[k]*z%P for k in range(N)]
                R+=1;break
    return len(cols),R
if __name__=='__main__':
    for diag,seed,R in [(True,20261230,108),(False,20261231,107),(False,20261232,108)]:
        n,r=run(diag,seed)
        print(diag,seed,n,r)
        assert (n,r)==(108,R)
    print('PASS two actual full witness matrices, one deficient specialization recorded')
