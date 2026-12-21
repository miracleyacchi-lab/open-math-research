#!/usr/bin/env python3
"""Extract and check the smallest archived terminal D8 minor; no Lean replay."""
from hashlib import sha256
from pathlib import Path
import json, sys
trace, roster, output = map(Path,sys.argv[1:])
assert sha256(trace.read_bytes()).hexdigest() == "9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830"
assert sha256(roster.read_bytes()).hexdigest() == "7c7e49e9bae44c2d81b0d474b07b0f09d2a014313d0ecab679cfb3ab755f0e85"
p=1009
d=json.loads(roster.read_text())
r=d["ranks"]["window:61"]
assert (d["field"],d["windows"][61])==(p,[373,374,375,375,3,11,0])
assert r["input_shape"]==[49,11] and r["kernel_shape"]==[11,0]
assert r["pivot_cols"]==list(range(11)) and r["free_cols"]==[]
with trace.open() as f:
    for line in f:
        if line.strip()=="kernel window 61":
            words=next(f).split()
            assert words[:4]==["mat","input","49","11"]
            values=list(map(int,words[4:]))
            break
    else: raise AssertionError("terminal record not found")
assert len(values)==49*11 and all(0<=v<p for v in values)
digest=lambda xs: sha256(b"".join(x.to_bytes(2,"little") for x in xs)).hexdigest()
assert digest(values)==r["physical_matrix_u16le_sha256"]
M=[values[k:k+11] for k in range(0,len(values),11)]
rows=r["pivot_rows"]
assert rows==[48,0,1,2,3,4,5,6,7,8,9]
A=[M[i] for i in rows]
n=len(rows)
Q=[a[:]+[int(i==j) for j in range(n)] for i,a in enumerate(A)]
pivots=[]
for k in range(n):
    i=next(i for i in range(k,n) if Q[i][k])
    Q[k],Q[i]=Q[i],Q[k]
    pivots.append(Q[k][k])
    z=pow(Q[k][k],-1,p)
    Q[k]=[x*z%p for x in Q[k]]
    for i in range(n):
        if i!=k:
            z=Q[i][k]
            Q[i]=[(a-z*b)%p for a,b in zip(Q[i],Q[k])]
C=[row[n:] for row in Q]
assert all(sum(C[i][k]*A[k][j] for k in range(n))%p==int(i==j) for i in range(n) for j in range(n))
assert all(sum(A[i][k]*C[k][j] for k in range(n))%p==int(i==j) for i in range(n) for j in range(n))
emit=lambda v: "#["+",".join(map(emit,v))+"]" if isinstance(v,list) else str(v)
record=dict(field=p,window=61,windowShape=d["windows"][61],rows=rows,
    fullMatrixSha256=r["physical_matrix_u16le_sha256"],selectedMatrix=A,leftInverse=C,
    selectedSha256=digest([x for row in A for x in row]),
    leftInverseSha256=digest([x for row in C for x in row]),pivots=pivots)
(output/"terminal-certificate.json").write_text(json.dumps(record,sort_keys=True,separators=(",",":"))+"\n")
s=(output/"TerminalNumeric.template").read_text()
for a,b in {"ROWS":rows,"MINOR":A,"LEFTINV":C}.items():
    s=s.replace("@"+a+"@",emit(b))
assert "@" not in s
(output/"BandD8TerminalNumeric1116.lean").write_text(s)
print(json.dumps({k:v for k,v in record.items() if k not in ("selectedMatrix","leftInverse")}))
