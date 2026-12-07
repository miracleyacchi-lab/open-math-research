"""Literal check of one three-dimensional group plus paired groups.

The third point of each width-two block has a non-affine core tail.
Controls set those tails to zero and retain the resulting rank loss.
No reduced conormal equations are used by the C++ verifier.
"""
from pathlib import Path
import hashlib,json,re,subprocess,tempfile,time
import numpy as np

HERE=Path(__file__).resolve().parent

def modular_rank(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p;r=0
    for c in range(M.shape[1]):
        q=next((i for i in range(r,len(M)) if M[i,c]),None)
        if q is None:continue
        M[[r,q]]=M[[q,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        for i in range(r+1,len(M)):M[i]=(M[i]-M[i,c]*M[r])%p
        r+=1
        if r==len(M):break
    return r

def invertible(n,p,rng):
    while True:
        M=rng.integers(0,p,(n,n),dtype=np.int64)
        if modular_rank(M,p)==n:return M

def factors(t,h,q,k,p,zero_tail=False,trial=0):
    assert 1<=h<=t and 0<=k<=h*h and q>=1
    a=2*t+3;W=2*q;m=W+h;r0=a*q
    rng=np.random.default_rng(120700000+p+10000*t+1000*h+10*q+k+trial*10000000)
    F=[];slopes=[set() for _ in range(t)]
    heads=np.array([[1,0,1],[0,1,1]],dtype=np.int64)
    for b in range(q):
        for i in range(t):
            P=invertible(2,p,rng);Z=invertible(2,p,rng)
            for c in range(2):
                tau=int(rng.integers(0,p))
                while tau in slopes[i]:tau=int(rng.integers(0,p))
                slopes[i].add(tau)
                x=np.zeros(a,np.int64);x[2*i:2*i+2]=[1,tau]
                y=np.zeros(m,np.int64);z=y.copy()
                y[2*b:2*b+2]=P[:,c];z[2*b:2*b+2]=Z[:,c]
                y[W:]=rng.integers(0,p,h);z[W:]=rng.integers(0,p,h)
                F.append((x,y,z))
        X=invertible(3,p,rng)
        u=rng.integers(0,p,h);v=rng.integers(0,p,h)
        for c in range(3):
            x=np.zeros(a,np.int64);x[2*t:]=X[:,c]
            y=np.zeros(m,np.int64);z=y.copy()
            y[2*b:2*b+2]=heads[:,c];z[2*b:2*b+2]=heads[:,c]
            if c==2 and not zero_tail:y[W:]=u;z[W:]=v
            F.append((x,y,z))
    assert len(F)==r0
    for _ in range(k):
        x=rng.integers(0,p,a);y=np.zeros(m,np.int64);z=y.copy()
        y[W:]=rng.integers(0,p,h);z[W:]=rng.integers(0,p,h)
        F.append((x,y,z))
    return a,m,r0,F

def check(t,h,q,k,p,exe,zero=False):
    tag=f't{t}_h{h}_q{q}_k{k}_p{p}'+('_zero_tail' if zero else '')
    scalar=h*h-(2*(t-h)+1)*q-k
    # The zero-tail controls are subabundant, so their precise predicted
    # loss is three per head block, in addition to the repaired corank.
    if zero:assert scalar>=0
    expected_corank=(2*t+3)*max(0,scalar)+(3*q if zero else 0)
    for trial in range(3):
        a,m,r0,F=factors(t,h,q,k,p,zero,trial)
        data=f'{a} {m} {len(F)} {p} {r0}\n'+''.join(' '.join(map(str,np.concatenate(f)))+'\n' for f in F)
        path=HERE/(tag+'.txt');path.write_text(data)
        start=time.monotonic()
        run=subprocess.run([str(exe),str(path)],capture_output=True,text=True)
        assert run.returncode in (0,2),(run.returncode,run.stderr)
        rank=int(re.search(r' rank=(\d+) ',run.stdout).group(1))
        record=dict(tag=tag,t=t,h=h,q=q,k=k,p=p,a=a,m=m,pure=r0,points=len(F),
                    zero_tail=zero,expected_corank=expected_corank,
                    actual_corank=a*m*m-rank,trial=trial,
                    factor_sha256=hashlib.sha256(data.encode()).hexdigest(),
                    stdout=run.stdout,seconds=round(time.monotonic()-start,3))
        (HERE/(tag+'.log')).write_text(run.stdout+run.stderr)
        print(json.dumps(record),flush=True)
        if record['actual_corank']==expected_corank:return record
        print('RETRY',tag,trial,flush=True)
    raise AssertionError(record)

if __name__=='__main__':
    cases=[(1,1,2,0),(2,2,3,0),(2,2,3,1),(3,3,3,0),
           (3,3,3,3),(3,2,4,0),(4,4,4,0),(4,4,4,4),
           (4,3,4,0),(5,4,5,0),(5,5,5,4)]
    results=[]
    with tempfile.TemporaryDirectory(prefix='odd_partial_') as tmp:
        exe=Path(tmp)/'literal_partial'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'literal_partial.cpp'),'-o',str(exe)],check=True)
        for p in (1009,1013):
            for c in cases:
                results.append(check(*c,p,exe))
            for c in [(3,3,3,3),(4,4,4,4)]:
                results.append(check(*c,p,exe,zero=True))
    (HERE/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    print('ALL_22_ODD_REPAIRED_PARTIALS_AND_4_ZERO_TAIL_CONTROLS_PASS')
