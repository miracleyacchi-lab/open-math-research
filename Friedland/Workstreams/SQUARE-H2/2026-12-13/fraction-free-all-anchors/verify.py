#!/usr/bin/env python3
"""Regenerate and verify all division-free X and projected radial certificates."""
import json
from pathlib import Path
P=1009
def draw(s):
    while True:
        s=(1664525*s+1013904223)%4294967296
        yield (s//256)%P
def proj(y,w,h):
    l=0 if y[0] else 1
    assert y[l]
    return [(y[l]*w[j]-w[l]*y[j])%P for j in [1-l]+list(range(2,h+2))]
def replay(A,cols,code):
    r=len(A)
    A=[[row[j] for j in cols] for row in A]
    for _ in cols:
        t=code%r;code//=r
        p=A[t]
        assert p[0]
        A=[[v if row[0]==0 else (p[0]*v-row[0]*p[j+1])%P
            for j,v in enumerate(row[1:])] for row in A]
    assert code==0
def main():
    data=json.loads(Path(__file__).with_name("audit.json").read_text())
    checks=nt=0
    for c in data["profiles"]:
        a,h,k=c["a"],c["h"],c["k"]
        H=h+2;b=2*h+1;n=min(a-1,b)
        rng=draw(c["seed"])
        if not c["coordinate"]:
            for _ in range(2*k*h):next(rng)
        for t in c["templates"]:
            f=[[next(rng) for _ in range(a+2*H)] for _ in range(a)]
            X=[row[:a] for row in f]
            Y=[row[a:a+H] for row in f]
            Z=[row[a+H:] for row in f]
            replay(X,list(range(a)),int(t["x"]))
            assert len(t["rad"])==a
            for i,(mask,tr) in enumerate(t["rad"]):
                A=[]
                for j in range(a):
                    if i==j:continue
                    y,z=proj(Y[i],Y[j],h),proj(Z[i],Z[j],h)
                    A.append([y[0]*v%P for v in z]+[v*z[0]%P for v in y[1:]])
                cols=[j for j in range(b) if mask>>j&1]
                assert len(cols)==n
                replay(A,cols,int(tr))
                checks+=1
            nt+=1
        print("PASS",a,c["m"],len(c["templates"]),flush=True)
    assert (nt,checks)==(231,2807)
    print("ALL_OK",nt,checks,"arithmetic only")
if __name__=="__main__":main()
