#!/usr/bin/env python3
"""Replay the small residual after the k=14 Walsh construction."""
import json,sys
from verify_symbolic_seed_examples import syndrome,rows_of_check
from verify_certificates import require,bareiss,index_list

def build_residual():
    h,m=1,4
    H=[v for v in range(1,1<<m) if v!=h]
    L=H.copy()
    i,j=H.index(2),H.index(3)
    L[i],L[j]=L[j],L[i]
    k=len(H)
    G=range(1<<k)
    rows=rows_of_check(H,m)
    W={syndrome(l,rows) for l in range(1<<m)}
    require(all(syndrome(x,L)==0 for x in W),"invalid descend")
    canon=lambda y:min(y^w for w in W)
    A=[x for x in G if syndrome(x,H)==h]
    E=[v for v in G if syndrome(v,L)==h and v==canon(v)]
    require(len(A)==1024 and len(E)==64,"incorrect fixed residual sizes")
    signs=[[-1 if (x&v).bit_count()%2 else 1 for x in A] for v in E]
    return k,A,E,signs

def real_values(z,A,p):
    inv=[pow(t,-1,p) for t in z]
    entries=[]
    for x in A:
        v=1
        for i,t in enumerate(z):
            if (x>>i)&1:
                v=v*t%p
        entries.append([v]+[(v*inv[i])%p if (x>>i)&1 else 0 for i in range(len(z))])
    return entries

def project(z,A,signs,p):
    values=real_values(z,A,p)
    return [[sum(sign*entry[j] for sign,entry in zip(row,values))%p
             for j in range(len(z)+1)] for row in signs]

def reconstructed(points,p):
    k,A,E,signs=build_residual()
    require(p == 101 and len(points)==5,"expected fixed prime and five owner tuples")
    require(all(len(z)==k and all(type(t) is int and 0<t<p for t in z) for z in points),"invalid normalized factors")
    cols=[project(z,A,signs,p) for z in points]
    return [sum((cols[j][i] for j in range(5)),[]) for i in range(len(E))]

def verify(cert):
    p=cert["modulus"]
    B=reconstructed(cert["points"],p)
    for name,r,c in [("floor",60,60),("ceiling",64,75)]:
        rows,cols=cert[name]["rows"],cert[name]["columns"]
        require(len(rows)==len(cols)==r and index_list(rows,64) and index_list(cols,c),"invalid quotient minor")
        det=bareiss([[B[i][j] for j in cols] for i in rows]) % p
        require(det!=0 and det==cert[name]["det_mod_101"],"zero or mismatched quotient minor")
        print(f"{name}: exact quotient minor {r} × {r}, det mod {p} = {det}; ambient rank {16320+r}")
    print("PASS: k=14, s=1092 and s=1093, literal integer configuration and residual Fourier map.")

if __name__=="__main__":
    with open(sys.argv[1],encoding="utf-8") as f:
        verify(json.load(f))
