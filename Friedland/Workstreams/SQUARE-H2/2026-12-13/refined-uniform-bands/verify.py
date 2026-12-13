#!/usr/bin/env python3
from fractions import Fraction as Q
from pathlib import Path
import csv,json
HERE=Path(__file__).resolve().parent
bands=json.loads((HERE/"audit.json").read_text())["bands"]
src=HERE.parent/"compact-carry-generation"/"codes.csv"
rows=list(csv.DictReader(src.open()))
for x in bands:
    A,c,G,C,H,J=x["A"],Q(x["c"]),x["G"],x["C"],x["H"],x["J"]
    d=Q(x["d"]) if x["d"] else None
    al=c/(1+2*c);be=d/(1+2*d) if d else Q(1,2);eta=int(d is not None);b=Q(2,G-1)
    assert (al,be,eta,b)==(Q(x["alpha"]),Q(x["beta"]),x["eta"],Q(x["b"]))
    guards=[2*al-b,(2*al-b)*c*A-1-C,2*al*c*A-1-H-2*G+1,
            al*(A-2)-3-H/2+1,al*A-b-H-1,3*al*A-3*b-3-2*J-2,al*A-b-4,c*A-J-3]
    # Use exact integer half for H (always even).
    guards[3]=al*(A-2)-3-Q(H,2)+1
    assert guards==[Q(v) for v in x["guards"]] and min(guards)>=0
    polys=dict(scalar=(al*c-be*be,2*al*al-(b+1)*c-(2*eta+2*G-1)*be,-C-eta*eta-(2*G-1)*eta-G*G+G),
      pair=(al*c,2*al*al-(b+H+1)*c-(H-1)*be,-C-(H-1)*eta+Q(3*H*H,4)),
      triple=(3*al*c,6*al*al-(3*b+3+2*J+2)*c,J*J+2*J+2-3*C),
      rank0=(al*c,2*al*al-(b+4)*c,4-C))
    for name,(q,l,z) in polys.items():
        shifted=[q,2*q*A+l,q*A*A+l*A+z]
        assert shifted==[Q(v) for v in x["poly"][name]] and min(shifted)>=0
def region(x,a,m):
    return a>=x["A"] and m>=Q(x["c"])*a and (x["d"] is None or m<=Q(x["d"])*a)
covered=[(int(r["a"]),int(r["m"])) for r in rows if any(region(x,int(r["a"]),int(r["m"])) for x in bands)]
assert len(rows)==495 and len(covered)==183
print("ALL_OK",len(bands),"unbounded band certificates",len(covered),"removed,",len(rows)-len(covered),"remain")
