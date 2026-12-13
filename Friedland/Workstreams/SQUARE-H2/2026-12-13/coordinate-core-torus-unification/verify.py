#!/usr/bin/env python3
"""Deterministic exact arithmetic replay of all 25 coordinate-core profiles.
The certificate is a local matrix plus ordered small column-group ranks.
No large global matrix is formed.
"""
import json
from pathlib import Path
P = 1009

def eliminate(rows, n):
    rank=0
    for j in range(n):
        k=next((k for k in range(rank,len(rows)) if rows[k][j]),None)
        if k is None:
            continue
        rows[rank],rows[k]=rows[k],rows[rank]
        pivot=rows[rank]
        inv=pow(pivot[j],-1,P)
        for l in range(j,len(pivot)):
            pivot[l]=pivot[l]*inv%P
        for row in rows[rank+1:]:
            z=row[j]
            if z:
                for l in range(j,len(row)):
                    row[l]=(row[l]-z*pivot[l])%P
        rank+=1
        if rank==len(rows):
            break
    return rank

def coefficients(seed,n):
    out=[]
    for _ in range(n):
        seed=(1664525*seed+1013904223)&0xffffffff
        out.append((seed>>8)%P)
    return out

def verify(case):
    a,m,h,q,k,d,N=(case[x] for x in ("a","m","h","q","k","d","N"))
    assert a>=2 and 0<=k<=min(a,h) and m==2*q+h and q*d>=N
    den=a+2*m-2
    assert a*q+k==(a*m*m+den-1)//den==case["r"]
    assert N==a*h*h-k*(a+2*h-2) and d==a*(a-2*h-2)+4*k
    H=h+2
    border=[]; core=[]
    for i in range(a):
        for j in range(H):
            for l in range(H):
                if j<2 or l<2:
                    border.append((i,j,l))
                elif not any((i==t)+(j==t+2)+(l==t+2)>=2 for t in range(k)):
                    core.append((i,j,l))
    assert len(border)==4*a*(h+1)==case["border"] and len(core)==N
    coords=border+core
    f=coefficients(case["seed"],a*(a+2*H))
    rows=[]
    for t in range(a):
        v=f[t*(a+2*H):(t+1)*(a+2*H)]
        X,Y,Z=v[:a],v[a:a+H],v[a+H:]
        for l in range(a):
            rows.append([Y[j]*Z[z]%P if i==l else 0 for i,j,z in coords])
        for l in range(H):
            rows.append([X[i]*Z[z]%P if j==l else 0 for i,j,z in coords])
        for l in range(H):
            rows.append([X[i]*Y[j]%P if z==l else 0 for i,j,z in coords])
    for t in range(k):
        for l in range(2):
            rows.append([int(i==t and j==l and z==t+2) for i,j,z in coords])
        for l in range(2):
            rows.append([int(i==t and j==t+2 and z==l) for i,j,z in coords])
    b=len(border)
    rb=eliminate(rows,b)
    assert rb==b and all(not any(row[:b]) for row in rows[rb:])
    S=[row[b:] for row in rows[rb:]]
    rs=eliminate(S,N)
    assert rs==d
    S=S[:rs]
    W=case.get("weights",[h*h*i for i in range(a)]+[h*j for j in range(h)]+list(range(h)))
    w=[W[i]+W[a+j-2]+W[a+h+z-2] for i,j,z in core]
    assert len(set(w))==N
    order=sorted(range(N),key=w.__getitem__)
    groups=0
    for j in range(0,N,d):
        cols=order[j:j+d]
        assert eliminate([[row[c] for c in cols] for row in S],len(cols))==len(cols)
        groups+=1
    assert groups==case["groups"] and groups<=q
    print("OK",a,m,"border",rb,"residual",rs,"groups",groups,flush=True)

def main():
    assert all(P%i for i in range(2,32))
    cases=json.loads(Path(__file__).with_name("audit.json").read_text())["profiles"]
    for case in cases:
        verify(case)
    print("ALL_OK",len(cases),"anchors",sum(c["groups"] for c in cases),"small checks")
    print("Arithmetic verification only, not Lean or official acceptance.")

if __name__=="__main__":
    main()
