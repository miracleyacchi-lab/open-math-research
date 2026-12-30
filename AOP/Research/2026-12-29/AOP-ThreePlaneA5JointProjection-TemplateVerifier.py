# Exact residual matrices for projected A5 three-plane owner type.
# Actual coordinate BC diagonal owners, five from each of:
# span(e0,e1), span(e2,e3), span(e4,e0+e2).
# All arithmetic mod prime1009. Removing each cell's exact owner span
# via nullspace basis gives residual Jacobian; full rank certifies full tangent.
P=1009; d=5; n=15
def run(diag,seed):
    state=seed
    def rnd():
        nonlocal state
        state=(1664525*state+1013904223)&0xffffffff
        return state%1008+1
    inv=[0]*P;inv[1]=1
    for i in range(2,P):inv[i]=(- (P//i)*inv[P%i])%P
    def av():
        out=[]
        for i in range(n):
            a,b=rnd(),rnd()
            out.append([a,b,0,0,0] if i<5 else [0,0,a,b,0] if i<10 else [b,0,b,0,a])
        return out
    X=av();Y=X if diag else av()
    def normals(a,b):
        mat=[a[:],b[:]];piv=[];r=0
        for j in range(d):
            if r==2:break
            i=next((i for i in range(r,2) if mat[i][j]),None)
            if i is None:continue
            mat[i],mat[r]=mat[r],mat[i]
            z=inv[mat[r][j]]
            for k in range(j,d):mat[r][k]=mat[r][k]*z%P
            for k in range(2):
                if k==r:continue
                q=mat[k][j]
                for l in range(j,d):mat[k][l]=(mat[k][l]-q*mat[r][l])%P
            piv.append(j);r+=1
        assert r==2
        out=[]
        for j in range(d):
            if j in piv:continue
            v=[0]*d;v[j]=1
            for r in range(2):v[piv[r]]=(-mat[r][j])%P
            out.append(v)
        return out
    rows=[]
    for i in range(n):
        for j in range(n):
            if not diag or i!=j:
                rows.extend((i,j,a) for a in normals(X[i],Y[j]))
    R=len(rows);H=R//d;assert R==H*d
    fibers=[([rnd() for _ in range(n)],[rnd() for _ in range(n)]) for _ in range(H)]
    mat=[]
    for i,j,a in rows:
        v=[]
        for b,c in fibers:
            s=b[i]*c[j]%P
            v.extend(s*z%P for z in a)
        mat.append(v)
    rank=0
    for j in range(R):
        i=next((i for i in range(rank,R) if mat[i][j]),None)
        if i is None:continue
        mat[i],mat[rank]=mat[rank],mat[i]
        v=mat[rank];z=inv[v[j]]
        for k in range(j,R):v[k]=v[k]*z%P
        for i in range(rank+1,R):
            w=mat[i];a=w[j]
            if not a:continue
            w[j]=0
            for k in range(j+1,R):w[k]=(w[k]-a*v[k])%P
        rank+=1
    return R,H,rank
if __name__=='__main__':
    for diag,seed,want in [(True,20261235,(630,126,630)),(False,20261236,(675,135,675))]:
        out=run(diag,seed);print(diag,seed,*out,flush=True);assert out==want
