#!/usr/bin/env python3
"""Exact necessary congruence calculation, using a C++ bitwise search.
Run: python primary.py  (requires g++ with C++17 support).
Retained labels are candidates, not asserted primes.
"""
import json
from pathlib import Path
import subprocess
import tempfile

X = 51
LEVELS = [32,36,40,44,48,52]
TRIAL = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
BASES = (2,3,5,7,11,13,17,19,23,29,31,37)

def admissible(p):
    for ell in TRIAL:
        if p == ell: return True
        if p % ell == 0: return False
    d=p-1; s=0
    while d%2==0: d//=2; s+=1
    for b in BASES:
        if b>=p: continue
        x=pow(b,d,p)
        if x in (1,p-1): continue
        for _ in range(s-1):
            x=x*x%p
            if x==p-1: break
        else: return False
    return True

def log5(x,B):
    M=1<<B; x%=M
    if x%4==3: x=(-x)%M
    z=0
    for j in range(B-2):
        if pow(5,z,1<<(j+3)) != x%(1<<(j+3)): z+=1<<j
    assert pow(5,z,M)==x
    return z

def candidates(B):
    L=[]; rejected=0
    for h in range(1,B):
        for w in range(X+1):
            if (h+w)%2!=1: continue
            p=2**h*5**w-1
            if p<=5: continue
            if admissible(p): L.append((h,w,p,log5(p,B)))
            else: rejected+=1
    return L,rejected

def main():
    here=Path(__file__).resolve().parent
    out=[]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'search'
        subprocess.run(['g++','-O3','-std=c++17',str(here/'group_search.cpp'),'-o',str(exe)],check=True)
        for B in LEVELS:
            L,rejected=candidates(B)
            target=-log5(3,B)%(1<<(B-2))
            inp=f'{B-2} {X} {target} {len(L)}\n'+''.join(f'{l} {w}\n' for h,w,p,l in L)
            r=subprocess.run([str(exe)],input=inp,text=True,capture_output=True,check=True)
            a=r.stdout.split(); assert a[0]=='best' and a[2]=='nodes' and a[4]=='calls'
            out.append(dict(B=B,XMAX=X,candidate_count=len(L),composite_rejections=rejected,target=target,minimum=int(a[1]),nodes=int(a[3]),calls=list(map(int,a[5:]))))
    assert [r['minimum'] for r in out]==[24,29,33,44,51,52]
    print(json.dumps({'status':'PASS','results':out,'sentinel':52},indent=2))
if __name__=='__main__':main()
