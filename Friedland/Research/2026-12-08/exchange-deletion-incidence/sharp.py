import numpy as np
from verify import rank, ceildiv

# Construct K0 with protected coordinate pairs, then test augmented actual skew columns.
def test(a,m,j,p):
    r=ceildiv(a*m*m,a+2*m-2);h=a*m//2-r
    assert 1<=j<=m//2 and j*(a-1)<=h
    rng=np.random.default_rng(8201+a*100+m)
    dims=[2]*(a//2) if a%2==0 else [2]*((a-3)//2)+[3]
    eye=np.eye(m,dtype=np.int64);aj,ak=np.triu_indices(m,1)
    def wedge(v,w):return v[aj]*w[ak]-w[aj]*v[ak]
    def prod(x,z):return np.outer(x,z).ravel()%p
    # First group retains marked odd partner of every protected pair; other groups omit the pair entirely.
    groups=[]
    for gi,d in enumerate(dims):
        marks=[]
        if d==2:
            coords=([2*k for k in range(j)] if gi==0 else [])+list(range(2*j,m))
            for v in coords:marks.append((np.array([1,v+1]),eye[v],gi==0 and v<2*j))
        else:
            for v in range(2*j,m-1,2):
                X=rng.integers(0,p,(3,3))
                for k,w in enumerate((eye[v],eye[v+1],eye[v]+eye[v+1])):marks.append((X[k],w,False))
            if m%2:marks.append((rng.integers(0,p,3),eye[-1],False))
        groups.append(marks)
    assert sum(map(len,groups))==a*m//2-j*(a-1)
    excess=sum(map(len,groups))-r
    for marks in reversed(groups):
        while excess and marks and not marks[-1][2]:marks.pop();excess-=1
    assert excess==0
    total=0;increase=0
    for gi,(d,marks) in enumerate(zip(dims,groups)):
        cols=[]
        for x,w,_ in marks:
            pivot=np.flatnonzero(w)[0]
            cols.extend(prod(x,wedge(v,w)) for k,v in enumerate(eye) if k!=pivot)
        n=d*m*(m-1)//2
        K=np.array(cols,dtype=np.int64).reshape(-1,n).T
        rk=rank(K,p);assert rk==len(marks)*(m-1)
        C=[]
        for k in range(j):
            w,u=eye[2*k],eye[2*k+1]
            C.extend(prod(e,wedge(u,w)) for e in np.eye(d,dtype=np.int64))
            if gi==0:
                x=next(x for x,w0,flag in marks if flag and np.array_equal(w,w0))
                C.extend(prod(x,wedge(u,v)) for v in eye)
        inc=rank(np.concatenate([K,np.array(C).T],axis=1),p)-rk
        assert inc==j*((d-1)+(m-2) if gi==0 else d)
        total+=rk;increase+=inc
    assert total==r*(m-1) and increase==j*(a+m-3)
    print(f'GF({p}) {a}x{m}x{m}: r={r}, h={h}, protected_pairs={j}, K0={total}, gain={increase}',flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for a,m,j in ((9,9,1),(10,10,1),(13,13,2),(15,16,2),(16,16,2)):
            test(a,m,j,p)
