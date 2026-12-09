"""Exact GF checks of the repeated-full-mark interpolation theorem.
Each profile uses the same predetermined integer radial pairs at both primes.
No resampling. All prefix dimensions are checked including saturation.
"""
import hashlib
import itertools
import numpy as np

def vec(tag, n):
    return np.array([int.from_bytes(hashlib.sha256(f'{tag}/{i}'.encode()).digest()[:4], 'big') % 10007 for i in range(n)], dtype=np.int64)

class Echelon:
    def __init__(self,n,p): self.n=n; self.p=p; self.basis={}
    def add(self,row):
        p=self.p; row=row.copy()%p
        while True:
            nz=np.flatnonzero(row)
            if not len(nz): return
            i=int(nz[0]); b=self.basis.get(i)
            if b is None:
                self.basis[i]=row*pow(int(row[i]),-1,p)%p
                return
            row=(row-row[i]*b)%p
    @property
    def rank(self): return len(self.basis)

def check(groups,u,v,p):
    colors=list(itertools.chain.from_iterable([j+1]*n for j,n in enumerate(groups)))
    k=len(colors); a=k+u; b=k+v
    ii=[]; jj=[]; ww=[]
    for i in range(a):
        for j in range(b):
            if i<k and j<k:
                if i==j or colors[i]!=colors[j]: continue
                ws=[(-colors[i],1)]
            elif i<k: ws=[(-colors[i],1)]
            elif j<k: ws=[(-colors[j],1)]
            else: ws=[(1,0),(0,1)]
            for w in ws: ii.append(i); jj.append(j); ww.append(w)
    ii=np.array(ii); jj=np.array(jj); ww=np.array(ww)
    N=2*u*v+k*(u+v)+sum(g*(g-1) for g in groups)
    M=max((u+g)*(v+g)-g for g in groups)
    assert len(ii)==N
    ec=Echelon(N,p); tag=f'{groups}/{u}/{v}'
    tests=0; deficient=0
    for s in range(max((N+1)//2,M)+2):
        predicted=max(0,N-2*s,M-s)
        got=N-ec.rank
        if got!=predicted:
            print('FAIL',groups,u,v,p,s,got,predicted,flush=True);return tests,deficient,False
        tests+=1; deficient+=int(predicted>max(0,N-2*s))
        if predicted==0: break
        y=vec(f'{tag}/{s}/y',a); z=vec(f'{tag}/{s}/z',b); row=y[ii]*z[jj]
        for d in range(2): ec.add(row*ww[:,d])
    return tests,deficient,True

if __name__=='__main__':
    profiles=[(g,u,v) for g in [(2,),(3,),(4,),(5,),(2,1),(3,1),(4,1),(2,2),(3,2),(5,2),(1,1),(1,1,1),(1,1,1,1),(2,1,1),(3,1,1),(2,2,1),(4,2,1),(6,1,1)] for u,v in [(0,0),(0,1),(1,0),(0,2),(2,0),(0,4),(4,0),(1,1),(1,2),(2,1),(2,2),(2,4),(4,2),(4,4)]]
    tests=deficient=ok=fail=0
    for p in [1009,1013]:
        for g,u,v in profiles:
            t,d,s=check(g,u,v,p);tests+=t;deficient+=d;ok+=int(s);fail+=int(not s)
    print(f'profiles={len(profiles)} prime_profiles={2*len(profiles)} successes={ok} failed={fail} prefix_checks_before_any_failure={tests} scalar_obstruction_prefixes={deficient}')
    # A concrete infinite obstruction: k equal-slope full marks, u=v=1.
    for k in range(2,10002):
        N=k*k+k+2; M=k*k+k+1
        s=(N+1)//2
        assert M-s==k*(k+1)//2
    print('10000 exact arithmetic controls for equal-slope obstruction')
    if fail: raise SystemExit(1)
