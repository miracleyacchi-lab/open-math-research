"""Exact finite-field checks of independent three-arm ranks; no retries."""
import random, hashlib, json, sys
import numpy as np


def expected(d,p,q,k,l,s):
    H=p*q-min(s,p*q)
    return d*(p*q-H)+min(d*H,k*min(q,H)+l*min(p,H))


def eligible(d,p,q,k,l,s):
    H=p*q-min(s,p*q)
    return p>=2 and q>=2 and (H<=p+q-2 or k*q+l*p<=d*(p+q-2)) or (k==p and l==q and (d%2==0 or min(p,q)==1))


def factors(case,seed):
    d,p,q,k,l,s=case
    rng=random.Random(seed)
    v=lambda n: [rng.randrange(1,100000) for _ in range(n)]
    return [(v(d),v(p)) for _ in range(k)],[(v(d),v(q)) for _ in range(l)],[(v(p),v(q)) for _ in range(s)]


def matrix(case, fs, mod):
    d,p,q,*_=case
    cols=[]
    for x,y in fs[0]:
        x=np.array(x,dtype=np.int64)%mod; y=np.array(y,dtype=np.int64)%mod
        for j in range(q):
            m=np.zeros((d,p,q),np.int64);m[:,:,j]=x[:,None]*y[None,:]%mod;cols.append(m.ravel())
    for x,z in fs[1]:
        x=np.array(x,dtype=np.int64)%mod;z=np.array(z,dtype=np.int64)%mod
        for i in range(p):
            m=np.zeros((d,p,q),np.int64);m[:,i,:]=x[:,None]*z[None,:]%mod;cols.append(m.ravel())
    for y,z in fs[2]:
        y=np.array(y,dtype=np.int64)%mod;z=np.array(z,dtype=np.int64)%mod
        for h in range(d):
            m=np.zeros((d,p,q),np.int64);m[h,:,:]=y[:,None]*z[None,:]%mod;cols.append(m.ravel())
    return np.array(cols,dtype=np.int64).reshape((-1,d*p*q))


def rank(m,mod):
    m=m.copy();i=0
    for j in range(m.shape[1]):
        piv=np.flatnonzero(m[i:,j])
        if not len(piv):continue
        u=i+int(piv[0]);m[[i,u]]=m[[u,i]];m[i,j:]=m[i,j:]*pow(int(m[i,j]),-1,mod)%mod
        m[i+1:,j:]=(m[i+1:,j:]-m[i+1:,j,None]*m[i,j:])%mod
        i+=1
        if i==m.shape[0]:break
    return i


def independent(case,fs,mod):
    # Separately assemble scalar rows (ambient entries first), and eliminate
    # in reverse column order using a dictionary of normalized pivots.
    d,p,q,*_=case
    piv={}
    for h in range(d):
      for i in range(p):
       for j in range(q):
        row=[]
        for x,y in fs[0]:row += [x[h]*y[i] if j==t else 0 for t in range(q)]
        for x,z in fs[1]:row += [x[h]*z[j] if i==t else 0 for t in range(p)]
        for y,z in fs[2]:row += [y[i]*z[j] if h==t else 0 for t in range(d)]
        row=[v%mod for v in row[::-1]]
        while True:
            ix=next((t for t,v in enumerate(row) if v),None)
            if ix is None:break
            if ix not in piv:
                inv=pow(row[ix],-1,mod);piv[ix]=[v*inv%mod for v in row];break
            f=row[ix];row=[(v-f*w)%mod for v,w in zip(row,piv[ix])]
    return len(piv)


def main():
    rng=random.Random(6120901)
    cases=set()
    # dense range, arbitrary counts
    for _ in range(240):
        d,p,q=[rng.randint(2,7) for _ in range(3)]
        k,l=rng.randrange(d*p+1),rng.randrange(d*q+1)
        H=rng.randrange(p+q-1);s=p*q-H
        cases.add((d,p,q,k,l,s))
    # all-s extension, strictly outside dense region
    for _ in range(240):
        d,p,q=[rng.randint(2,8) for _ in range(3)]
        k=rng.randrange(min(d*p,d*(p+q-2)//q)+1)
        l=rng.randrange(min(d*q,(d*(p+q-2)-k*q)//p)+1)
        s=rng.randrange(p*q-(p+q-2))
        cases.add((d,p,q,k,l,s))
    # balanced even, include under-marked; all floor/ceil controls
    for d in (2,4,6,8,10):
      for p in range(1,8):
       for q in range(p,8):
        for s in {(d-2)*p*q//d,((d-2)*p*q+d-1)//d,rng.randrange(p*q+1)}:
            cases.add((d,p,q,p,q,s))
    # p=1 odd boundary
    for d in (1,3,5,7,9):
      for q in range(1,9):
       for s in (0,q//2,q):cases.add((d,1,q,1,q,s))
    cases=sorted(cases)
    # avoid oversized cases in diagnostics; the proof is symbolic.
    cases=[c for c in cases if c[0]*c[1]*c[2]<=360]
    failures=[]; checks=0; ind=0; cats={'dense':0,'propagation':0,'even_or_thin':0}
    for i,c in enumerate(cases):
        assert eligible(*c),c
        d,p,q,k,l,s=c;H=p*q-s
        cat='dense' if p>=2 and q>=2 and H<=p+q-2 else 'propagation' if p>=2 and q>=2 and k*q+l*p<=d*(p+q-2) else 'even_or_thin'
        cats[cat]+=1
        fs=factors(c, 202612090000+i); goal=expected(*c)
        for prime in (1009,1013):
            got=rank(matrix(c,fs,prime),prime);checks+=1
            if got!=goal:failures.append((c,prime,got,goal))
            if i%23==0 and d*p*q<=100:
                g2=independent(c,fs,prime);ind+=1
                assert g2==got,(c,prime,g2,got)
    # upper bound counterexample in characteristic zero: balanced d>2 min.
    special=(5,2,15,2,15,18)
    for prime in (1009,1013):
        fs=factors(special,99);got=rank(matrix(special,fs,prime),prime)
        assert got==expected(*special)==144,(got,expected(*special))
        assert independent(special,fs,prime)==got
    print(json.dumps({'cases':len(cases),'categories':cats,'checks':checks,'independent_checks':ind+2,'initial_failures':failures,'special':{'case':special,'rank':144,'ambient':150}},ensure_ascii=False,sort_keys=True))
    # Failures over finite fields are retained, not treated as refutations.


if __name__=='__main__':main()
