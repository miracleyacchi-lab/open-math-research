#!/usr/bin/env python3
"""Replay scalar hypotheses of the three H3 applications (not a Lean replay)."""
from pathlib import Path
from hashlib import sha256
import json, re
s = Path(__file__).with_name("PairPlateaus42.lean").read_bytes()
# Width and count triples agree with the explicit Lean terminal applications.
records = (
    (15, 64, 416, 419, 811, (16, 31, 62), (1, 13, 0)),
    (18, 50, 410, 413, 776, ( 9, 17, 33), (0,  1,12)),
    (19, 34, 312, 315, 556, ( 5,  9, 17), (0,  1,18)),
)
code = re.sub(r"\s+", "", s.decode())
out = []
for a, b, lo, hi, rank, (p,q,x), (n,m,r) in records:
    mdef = a*b-rank
    ell = a+b-2
    j = 2
    gp = j*ell-mdef
    D = j*(2*j-2)
    assert 4<=a<=b<lo<=hi<(a-1)*(b-1)
    assert j+1 <= a and 2*j <= a
    assert 2<=p<=q and 6<=q
    assert j*(p-1)+1 <= b and j*(q-1)+1 <= b
    assert 2*j < x and x-2*j+2 <= b
    assert gp*p >= (j-1)*ell and gp*q >= j*ell and gp*x >= D*ell
    assert p*n+q*m+x*r == hi
    bill = (j*p-(j-1))*n+(j*q-j)*m+(j*x-D)*r
    assert bill <= rank
    assert (rank-1)*ell < (mdef+1)*lo and mdef*hi <= rank*ell
    assert (mdef+1)*(lo-1) <= (rank-1)*ell and rank*ell < mdef*(hi+1)
    assert f"top_{a}_{b}:GridSpan{a}{b}{hi}{rank}:=triple_grid" in code
    assert f"(j:=2)(L:={p})(U:={p})(M:={q})(V:={q})(X:={x})(Y:={x})(n:={n})(m:={m})(r:={r})" in code
    assert f"interval_{a}_{b}{{c:ℕ}}(lo:{lo}≤c)(hi:c≤{hi})" in code
    for c in range(lo,hi+1):
        assert (a*b*c+(ell+c)-1)//(ell+c) == rank
    out.append(dict(a=a,b=b,lo=lo,hi=hi,rank=rank,E=mdef,owner_bill=bill,
                    price_margins=(gp*p-(j-1)*ell,gp*q-j*ell,gp*x-D*ell)))
print(json.dumps(dict(scope="scalar hypotheses only",lean_draft=str(Path("PairPlateaus42.lean")),
                      sha256=sha256(s).hexdigest(),cases=sum(d["hi"]-d["lo"]+1 for d in out),
                      records=out),indent=2))
