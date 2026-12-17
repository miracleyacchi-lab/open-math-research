"""Exact modular audit of the cross blocks of the checked Square61 seeds.
Source: Square61.table; SeedFamily.draw/factors/scaleInt; DiagonalStack.scale;
LiteralParameterGlue.crossEq, crossAt, entry. Rows and columns permuted.
Not a Lean proof or full Jacobian verification.
"""
import json,re,sys,time,hashlib
from pathlib import Path
import numpy as np
P=1009
def draws(seed,n):
    ans=[]
    for i in range(n):
        seed=(1664525*seed+1013904223)%(2**32)
        ans.append((seed//256)%P)
    return np.array(ans,dtype=np.int64)
def rank(A):
    A=A.copy(); r=0
    for c in range(A.shape[1]):
        cand=np.flatnonzero(A[r:,c])
        if not len(cand): continue
        j=r+int(cand[0]); A[[r,j]]=A[[j,r]]
        if r+1<len(A):
            A[r+1:,c:]=(A[r+1:,c:]-((A[r+1:,c]*pow(int(A[r,c]),-1,P))%P)[:,None]*A[r,c:][None,:])%P
        r+=1
        if r==len(A): break
    return r
def cross(x,y,z,b,c):
    a=x.shape[1]
    # Unknowns indexed (i,u,v); equations (t, v) owned by b and (t,u) by c.
    A=np.zeros((4*a,4*a),dtype=np.int64)
    for v in range(2):
        for u in range(2):
            A[v*a:(v+1)*a,u*2*a+v*a:u*2*a+(v+1)*a]=(x[b]*y[b,:,u,None])%P
            A[(2+u)*a:(3+u)*a,u*2*a+v*a:u*2*a+(v+1)*a]=(x[c]*z[c,:,v,None])%P
    return A
def main():
    s=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(s).hexdigest()=="978b9f73676c178409225be2e65e4e3cd1f509a383c8949505314ac22890d9b0"
    tab=s.decode().split("def table : Array Format := #[",1)[1].split("]\n",1)[0]
    rows=[tuple(map(int,r)) for r in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩",tab)]
    assert len(rows)==61
    results=[];start=time.monotonic()
    for a,m,q,h,k,n,r,seed in rows:
        data=draws(seed,2*k*h+n*a*(a+2*(h+2)))[2*k*h:].reshape(n,a,-1)
        scales=1+draws(173,q*a).reshape(q,a)%1008
        data=data[np.arange(q)%n]
        x=data[:,:,:a]*scales[:,None,:]%P
        y=data[:,:,a:a+2]; z=data[:,:,a+h+2:a+h+4]
        bad=[];count=0; minrank=4*a
        for b in range(q):
            for c in range(q):
                if b==c:continue
                rr=rank(cross(x,y,z,b,c)); count+=1; minrank=min(minrank,rr)
                if rr!=4*a:bad.append([b,c,rr])
        record=dict(a=a,m=m,q=q,n=n,checked=count,min_rank=minrank,deficient=bad)
        results.append(record)
        print(a,m,count,len(bad),minrank,flush=True)
    out=dict(prime=P,seconds=time.monotonic()-start,source_sha256=hashlib.sha256(s).hexdigest(),
             checked=sum(x["checked"] for x in results),full_rank=sum(x["checked"]-len(x["deficient"]) for x in results),
             complete_cases=sum(not x["deficient"] for x in results),cases=results)
    Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+"\n")
if __name__=="__main__":main()
