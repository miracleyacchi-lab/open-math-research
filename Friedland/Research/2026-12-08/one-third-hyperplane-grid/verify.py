from itertools import product
from random import Random

def dims(m):
    assert m >= 3
    d = 3 + m % 3
    return [d] + [3] * ((m-d)//3)

def count(p,q): return (p*q+2)//3

def factors(a,p,q,s,ny,nz):
    rng=Random(0)
    def v(n): return [rng.randrange(1,21) for _ in range(n)]
    return ([(v(a),v(p),v(q)) for _ in range(s)],
            [(v(a),v(p)) for _ in range(ny)],
            [(v(a),v(q)) for _ in range(nz)])

def columns(a,p,q,central,row,col,radial=False):
    coords=list(product(range(a),range(p),range(q)))
    out=[]
    for x,y,z in central:
        for i in range(a): out.append([(b==i)*y[c]*z[d] for b,c,d in coords])
        if not radial:
            for i in range(p): out.append([x[b]*(c==i)*z[d] for b,c,d in coords])
            for i in range(q): out.append([x[b]*y[c]*(d==i) for b,c,d in coords])
    for x,y in row:
        for i in range(q): out.append([x[b]*y[c]*(d==i) for b,c,d in coords])
    for x,z in col:
        for i in range(p): out.append([x[b]*(c==i)*z[d] for b,c,d in coords])
    return out

def rank_rows(cols,n,P):
    a=[list(x) for x in zip(*cols)]
    r=0
    for j in range(len(cols)):
        i=next((i for i in range(r,n) if a[i][j]%P),None)
        if i is None: continue
        a[r],a[i]=a[i],a[r]
        inv=pow(a[r][j]%P,-1,P)
        a[r]=[(x*inv)%P for x in a[r]]
        for i in range(r+1,n):
            k=a[i][j]%P
            if k: a[i]=[(x-k*y)%P for x,y in zip(a[i],a[r])]
        r+=1
        if r==n: break
    return r

def rank_cols(cols,n,P):
    basis={}
    for col in cols:
        v=[x%P for x in col]
        for i in range(n):
            if v[i]==0: continue
            if i not in basis:
                inv=pow(v[i],-1,P)
                basis[i]=[(x*inv)%P for x in v]
                break
            u=basis[i]; k=v[i]
            v=[(x-k*y)%P for x,y in zip(v,u)]
        if len(basis)==n: break
    return len(basis)

def check(a,p,q,s,ny,nz,radial):
    cols=columns(a,p,q,*factors(a,p,q,s,ny,nz),radial)
    n=a*p*q
    ranks=[fn(cols,n,P) for P in (1009,1013) for fn in (rank_rows,rank_cols)]
    assert ranks==[n]*4,(a,p,q,s,ny,nz,radial,ranks)
    return n,len(cols)

def global_control(b,c):
    a=(b+c-2)//2; bs,cs=dims(b),dims(c)
    rng=Random(20261208)
    def v(n): return [rng.randrange(1,100) for _ in range(n)]
    cells={(i,j):[(v(a),v(p),v(q)) for _ in range(count(p,q))] for i,p in enumerate(bs) for j,q in enumerate(cs)}
    rank=0
    for (i,j),central in cells.items():
        p,q=bs[i],cs[j]
        row=[(x,y) for (k,l),pts in cells.items() if k==i and l!=j for x,y,z in pts]
        col=[(x,z) for (k,l),pts in cells.items() if k!=i and l==j for x,y,z in pts]
        R=rank_cols(columns(a,p,q,central,row,col),a*p*q,1009)
        assert R==a*p*q,(a,b,c,i,j,R)
        rank+=R
    assert rank==a*b*c
    return a,rank,sum(map(len,cells.values()))

if __name__=='__main__':
    for p,q in product((3,4,5),repeat=2):
        print('GROW',p,q,check(3,p,q,count(p,q),2*p,0,True))
    cases=0
    for b in range(3,12):
        for c in range(b,12):
            if (b+c)%2: continue
            a=(b+c-2)//2; bs,cs=dims(b),dims(c)
            for p,q in product(sorted(set(bs)),sorted(set(cs))):
                s=count(p,q)
                ny=sum(count(p,v) for v in cs)-s
                nz=sum(count(v,q) for v in bs)-s
                print('BASE',a,b,c,p,q,check(a,p,q,s,ny,nz,False))
                cases+=1
    print('BASE CASES',cases,'GROWTH CASES',9,'rank evaluations',4*(cases+9))
    for b,c in [(6,12),(9,15),(10,12),(11,13),(12,12),(13,13),(14,16),(15,21)]:
        print('SHARED',b,c,global_control(b,c))
    for b in range(3,151):
        for c in range(3,151):
            if (b+c)%2: continue
            a=(b+c-2)//2; bs,cs=dims(b),dims(c)
            assert sum(count(p,q) for p in bs for q in cs)==count(b,c)
            assert (a*b*c+a+b+c-3)//(a+b+c-2)==count(b,c)
            for p in set(bs):
                z=min(t for t in range(3,12) if t%6==b%6 and p in dims(t))
                assert z<=b
    print('ARITHMETIC AND BASE COVERAGE',sum((b+c)%2==0 for b in range(3,151) for c in range(3,151)))
