#!/usr/bin/env python3
"""Exact small representative checks for the retained torus cross reduction."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

SOURCE = "ResearchVerification/Friedland/SquareH2/TorusAnchor13_258Input.lean"
BLOB = "c224ec398ed63472daa52043a634dd6854a70cf3"
PIN = "80f0c8717a7c5ee8b11bb870d5b8b12c52d89214"


def rank(a, p):
    a = [row[:] for row in a]
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        inv = pow(a[r][j], -1, p)
        for i in range(r+1, len(a)):
            z = a[i][j] * inv % p
            if z:
                for l in range(j, len(a[i])):
                    a[i][l] = (a[i][l] - z*a[r][l]) % p
        r += 1
    return r


def matrix(v, p, d):
    g = pow(11, 36, p)
    scales = [pow(g, d*i, p) for i in range(13)]
    return [
        [
            ((v[29*t+i]*v[29*t+13+u] if j == w else 0) if arm == 0
             else (v[29*t+i]*v[29*t+21+w]*scales[i] if j == u else 0)) % p
            for i in range(13) for u in range(2) for w in range(2)
        ]
        for t in range(13) for arm in range(2) for j in range(2)
    ]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=Path("."))
    args = parser.parse_args()
    data = subprocess.check_output(["git","-C",str(args.repo),"show",PIN+":"+SOURCE])
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == BLOB
    text = data.decode()
    base = re.search(r"pure := #\[([\s\S]*?)\]\s*\}", text).group(1)
    v = list(map(int, re.findall(r"\d+", base)))
    assert len(v) == 13*29
    for p, order in [(1009,28),(1013,23)]:
        assert all(p % i for i in range(2,int(p**.5)+1))
        g = pow(11,36,p)
        assert pow(g,order,p)==1
        assert all(pow(g,i,p)!=1 for i in range(1,order))
        print("ORDER",p,g,order)
    reps = {1009: set(range(1,28)), 1013: {d%23 for d in range(-125,126) if d and d%28==0}}
    assert len(reps[1013])==8
    assert all(d%28 in reps[1009] or d%23 in reps[1013] for d in range(-125,126) if d)
    for p, rs in reps.items():
        for d in sorted(rs):
            r = rank(matrix(v,p,d),p)
            print("RANK",p,d,r)
            assert r==52
    print("REPRESENTATIVES_OK", sum(map(len,reps.values())))
    print("Mathematical reduction only; no Lean or official acceptance.")


if __name__ == "__main__":
    main()
