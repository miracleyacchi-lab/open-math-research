from math import gcd
import numpy as np

def rank(M,P):
    M=np.asarray(M,dtype=np.int64).copy()%P; h,w=M.shape; r=0
    for j in range(w):
        nz=np.flatnonzero(M[r:,j])
        if not len(nz):continue
        i=r+int(nz[0]); M[[i,r]]=M[[r,i]]
        M[r,j:]=M[r,j:]*pow(int(M[r,j]),-1,P)%P
        M[r+1:,j:]=(M[r+1:,j:]-M[r+1:,j,None]*M[r,None,j:])%P
        r+=1
        if r==h:break
    return r

def jac(a,b,t,marked,dummy,P):
    I=np.eye(a,dtype=np.int64); J=np.eye(b,dtype=np.int64); K=np.eye(t,dtype=np.int64); cols=[]
    for x,y,z in marked:
        cols.extend([np.einsum('ai,b,t->abti',I,y,z).reshape(a*b*t,a),np.einsum('a,bi,t->abti',x,J,z).reshape(a*b*t,b),np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t)])
    for x,y in dummy:
        cols.append(np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t))
    return np.column_stack(cols)%P if cols else np.zeros((a*b*t,0),dtype=np.int64)

def pencil_delta(a,b,p,q):
    if a>b:a,b=b,a
    if p==0:return 2*max(0,a*b-q)
    if p==1:return max(0,(a-1)*(b-1)-q)+max(0,a*b-1-q)
    if p<=a:return max(0,2*a*b-p*(a+b)-2*q)
    if p>=b:return 0
    d=max(0,2*a-p);return max(0,d*(b-p)-q*min(2,d))

def explicit(a,b,p):
    assert 2<=p<=min(a,b)
    I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64)
    M=[(I[i],J[i],np.array([1,i+1])) for i in range(p)]
    N=[(I[i],J[j]) for i in range(p,a) for j in range(p,b)]
    leftovers=[]
    for arm,i in [(0,j) for j in range(p,b)]+[(1,i) for i in range(p,a)]:
        keep=len(leftovers)%2
        labels=[x for x in range(p) if p%2==0 or x!=keep]
        for j,k in zip(labels[::2],labels[1::2]):
            N.append((I[j]+I[k],J[i]) if arm==0 else (I[i],J[j]+J[k]))
        if p%2: leftovers.append((keep,i) if arm==0 else (i,keep))
    for (i,j),(k,l) in zip(leftovers[::2],leftovers[1::2]):
        N.append((I[i]+I[k],J[j]+J[l]))
    if len(leftovers)%2:
        i,j=leftovers[-1]; N.append((I[i],J[j]))
    return M,N

def random_jac(a,b,t,p,q,P,seed):
    rng=np.random.default_rng(seed)
    M=[(rng.integers(P,size=a),rng.integers(P,size=b),rng.integers(P,size=t)) for _ in range(p)]
    N=[(rng.integers(P,size=a),rng.integers(P,size=b)) for _ in range(q)]
    return jac(a,b,t,M,N,P)

def certify(a,b,t,p,q,delta,P):
    goal=a*b*t-delta
    for seed in range(6):
        got=rank(random_jac(a,b,t,p,q,P,seed),P)
        assert got<=goal,(a,b,t,p,q,P,got,goal)
        if got==goal:return seed
    raise RuntimeError((a,b,t,p,q,P,got,goal))

def overmarked_delta(a,b,t,p,q):
    assert p>=(a-1)*(t-1)+1
    d=max(0,a*t-p);return max(0,d*max(0,b-p)-min(t,d)*q)

def local2_needed(b,c,r):
    return next((p for p in range(r+1) if pencil_delta(b,c,p,r-p)==0),r+1)

def main():
    print('numpy',np.__version__,flush=True)
    for P in [1009,1013]:
        count=0
        for a in range(2,6):
            for b in range(a,7):
                for p in range(2,a+1):
                    M,N=explicit(a,b,p);D=2*a*b-p*(a+b); assert len(N)==(D+1)//2
                    for q in range(len(N)+1):
                        goal=2*a*b-pencil_delta(a,b,p,q)
                        assert rank(jac(a,b,2,M,N[:q],P),P)==goal,(a,b,p,q,P)
                        count+=1
        print('explicit pencil prefix',P,count,flush=True)
        count=retry=0
        for a,b in [(2,2),(2,5),(3,4),(3,7),(4,5),(5,6)]:
            for p in range(b+2):
                for q in sorted({0,1,2,max(0,(pencil_delta(a,b,p,0)+1)//2-1),(pencil_delta(a,b,p,0)+1)//2,(pencil_delta(a,b,p,0)+1)//2+1,a*b}):
                    retry+=certify(a,b,2,p,q,pencil_delta(a,b,p,q),P);count+=1
        print('random pencil',P,count,'seed increments',retry,flush=True)
        count=retry=0
        for a,t in [(2,3),(2,5),(3,3),(3,4),(4,3),(3,5)]:
            threshold=(a-1)*(t-1)+1
            for p in range(threshold,a*t+2):
                for b in sorted({max(1,p-1),p,p+1,p+3}):
                    d=max(0,a*t-p);u=max(0,b-p);h=min(t,d);cut=(d*u+h-1)//h if h else 0
                    for q in sorted({0,1,max(0,cut-1),cut,cut+1}):
                        retry+=certify(a,b,t,p,q,overmarked_delta(a,b,t,p,q),P);count+=1
        print('overmarked general width',P,count,'seed increments',retry,flush=True)
    count=0;cop=0
    for a in range(3,41):
        for b in range(a,81):
            c=a+b-2
            if a*b%2:continue
            r=a*b//2
            assert r*(a+b+c-2)==a*b*c
            x,y=(a,b) if a%2==0 else (b,a)
            assert x%2==0
            assert pencil_delta(y,c,y,r-y)==0
            assert x//2*y==r
            count+=1;cop+=gcd(c,r)==1
    print('perfect middle plane',count,'coprime',cop,flush=True)
    print('ALL_CHECKS_PASSED',flush=True)
if __name__=='__main__':main()
