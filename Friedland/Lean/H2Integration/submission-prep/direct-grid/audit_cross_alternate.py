"""Independent integer row construction and exact Python elimination.
Recheck every defective 1009 block and a deterministic control in each case.
The actual coordinates are canonical residues mod 1009, not changed between primes.
"""
import json,re,sys,time,hashlib
from pathlib import Path
from random import Random
P=1009
def d(seed,n):
    out=[]
    for _ in range(n):
        seed=(1664525*seed+1013904223)&0xffffffff
        out.append((seed>>8)%P)
    return out
def actual(a,q,h,k,n,seed):
    raw=d(seed,2*k*h+n*a*(a+2*(h+2)))
    w=d(173,q*a)
    points=[]
    for b in range(q):
        group=[]
        for t in range(a):
            j=2*k*h+(b%n*a+t)*(a+2*(h+2))
            x=[raw[j+i]*(1+w[b*a+i]%1008)%P for i in range(a)]
            yy=raw[j+a:j+a+2];zz=raw[j+a+h+2:j+a+h+4]
            group.append((x,yy,zz))
        points.append(group)
    return points
def matrix(a,pts,b,c):
    rows=[]
    for t in range(a):
        for v in range(2):
            x,y,z=pts[b][t]
            rows.append([x[i]*y[u] if j==v else 0 for i in range(a) for u in range(2) for j in range(2)])
        for u in range(2):
            x,y,z=pts[c][t]
            rows.append([x[i]*z[v] if j==u else 0 for i in range(a) for j in range(2) for v in range(2)])
    return rows
def rk(A,p):
    A=[[x%p for x in row] for row in A];r=0
    for j in range(len(A[0])):
        t=next((i for i in range(r,len(A)) if A[i][j]),None)
        if t is None:continue
        A[r],A[t]=A[t],A[r]
        inv=pow(A[r][j],-1,p)
        for i in range(r+1,len(A)):
            if A[i][j]:
                v=A[i][j]*inv%p
                A[i][j:]=[(u-v*w)%p for u,w in zip(A[i][j:],A[r][j:])]
        r+=1
    return r
def main():
    raw=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="978b9f73676c178409225be2e65e4e3cd1f509a383c8949505314ac22890d9b0"
    rows=[tuple(map(int,r)) for r in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩",raw.decode().split("def table : Array Format := #[",1)[1].split("]\n",1)[0])]
    previous=json.loads(Path(sys.argv[2]).read_text())
    assert len(rows)==len(previous["cases"])==61
    bad=[];controls=0;start=time.monotonic()
    rng=Random(1729)
    for (a,m,q,h,k,n,r,seed),old in zip(rows,previous["cases"]):
        assert (a,m,q,n)==tuple(old[x] for x in ("a","m","q","n"))
        pts=actual(a,q,h,k,n,seed)
        deficient={(b,c):s for b,c,s in old["deficient"]}
        for b,c in [(0,1),rng.choice([(b,c) for b in range(q) for c in range(q) if b!=c])]:
            assert rk(matrix(a,pts,b,c),1009)==deficient.get((b,c),4*a)
            controls+=1
        for (b,c),s in deficient.items():
            A=matrix(a,pts,b,c)
            assert rk(A,1009)==s
            z=[(p,rk(A,p)) for p in (1013,1019,1021)]
            bad.append(dict(a=a,m=m,b=b,c=c,rank1009=s,alternate=z,closed=any(r==4*a for p,r in z)))
    dct=dict(seconds=time.monotonic()-start,controls=controls,deficient_checked=len(bad),
             repaired_by_other_prime=sum(x["closed"] for x in bad),unresolved=[x for x in bad if not x["closed"]],details=bad)
    Path(sys.argv[3]).write_text(json.dumps(dct,indent=2)+"\n")
    print({k:v for k,v in dct.items() if k!="details"})
if __name__=="__main__":main()
