#!/usr/bin/env python3
"""Reproduce the one-base-matrix / fourteen Fourier blocks / one cross witness."""
import argparse
import hashlib
import re
import subprocess

PIN = "b0046fc8a03520d23a55e4d514905fdbb7be6976"
SOURCE = "ResearchVerification/Friedland/SquareH2/TorusAnchor13_258Input.lean"
BLOB = "c224ec398ed63472daa52043a634dd6854a70cf3"
P = 1009
A = [495,274,695,154,351,992,928,667,262,405,672,571,158]
Y = [809,325,910,764,334,281]
Z = [433,919,285,143,49,1005]

def eliminate(rows, n):
    rows = [list(row) for row in rows]
    rank = 0
    for j in range(n):
        k = next((k for k in range(rank, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[k], rows[rank] = rows[rank], rows[k]
        pivot = rows[rank]
        inv = pow(pivot[j], -1, P)
        for l in range(j, len(pivot)):
            pivot[l] = pivot[l] * inv % P
        for row in rows[rank+1:]:
            v = row[j]
            if v:
                for l in range(j, len(row)):
                    row[l] = (row[l] - v*pivot[l]) % P
        rank += 1
    return rank, rows

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    args = ap.parse_args()
    raw = subprocess.check_output(["git","-C",args.repo,"show",PIN+":"+SOURCE])
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == BLOB
    source = raw.decode()
    def data(name):
        return list(map(int,re.findall(r"\d+",re.search(name+r" := #\[([\s\S]*?)\]",source).group(1))))
    pure, marks = data("pure"), data("marks")
    assert len(pure) == 377 and len(marks) == 100
    for t in range(4):
        assert marks[25*t:25*t+25] == [int(i in (t,13+t,19+t)) for i in range(25)]
    assert all(P % i for i in range(2,32))
    assert pow(11,1008,P)==1 and all(pow(11,1008//q,P)!=1 for q in (2,3,7))
    g=pow(11,72,P)
    assert pow(g,14,P)==1 and pow(g,7,P)!=1 and pow(g,2,P)!=1
    assert (13*258**2+526)//527 == 1642 == 126*13+4

    border = [(i,j,k) for i in range(13) for j in range(8) for k in range(8) if j<2 or k<2]
    core = [(i,j,k) for i in range(13) for j in range(6) for k in range(6)]
    coords = border+[(i,j+2,k+2) for i,j,k in core]
    rows = []
    for t in range(13):
        x,y,z = pure[29*t:29*t+13],pure[29*t+13:29*t+21],pure[29*t+21:29*t+29]
        for l in range(13):
            rows.append([y[j]*z[k]%P if i==l else 0 for i,j,k in coords])
        for l in range(8):
            rows.append([x[i]*z[k]%P if j==l else 0 for i,j,k in coords])
        for l in range(8):
            rows.append([x[i]*y[j]%P if k==l else 0 for i,j,k in coords])
    for t in range(4):
        for l in range(2):
            rows.append([int(i==t and j==l and k==t+2) for i,j,k in coords])
        for l in range(2):
            rows.append([int(i==t and j==t+2 and k==l) for i,j,k in coords])
    assert len(rows)==393 and len(coords)==832 and len(border)==364
    rb, reduced = eliminate(rows, len(border))
    assert rb==364
    assert all(not any(row[:364]) for row in reduced[rb:])
    rs, residual = eliminate([row[364:] for row in reduced[rb:]],468)
    assert rs==3
    S = residual[:rs]
    active = [(n,A[i]+Y[j]+Z[k]) for n,(i,j,k) in enumerate(core)
              if not any((i==t)+(j==t)+(k==t)>=2 for t in range(4))]
    assert len(active)==376
    for r in range(14):
        inds=[(n,w) for n,w in active if w%14==r]
        M=[[s[n]*pow(11,b*w,P)%P for n,w in inds] for b in range(9) for s in S]
        rank,_=eliminate(M,len(inds))
        assert rank==len(inds)==(26 if r in (2,13) else 27)
        print("FOURIER",r,len(inds),rank)
    cross=[]
    for t in range(13):
        for arm in range(2):
            for j in range(2):
                cross.append([
                    ((pure[29*t+i]*pure[29*t+13+u] if j==v else 0) if arm==0
                     else (pure[29*t+i]*pure[29*t+21+v]*pow(11,36*i,P) if j==u else 0))%P
                    for i in range(13) for u in range(2) for v in range(2)])
    rank,_=eliminate(cross,52)
    assert rank==52
    print("BORDER",rb,"RESIDUAL",rs,"CORE",len(active),"CROSS",rank)
    print("Mathematical finite arithmetic only, not Lean or official acceptance.")

if __name__=="__main__":
    main()
