#!/usr/bin/env python3
"""Extract exact one-step factors for the D8 terminal minor (finite C evidence)."""
from pathlib import Path
from hashlib import sha256
import json,sys
trace, terminal, out=map(Path,sys.argv[1:])
assert sha256(trace.read_bytes()).hexdigest()=="9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830"
assert sha256(terminal.read_bytes()).hexdigest()=="c997efece1b65a305dca2551b1fb540628f0a6141032582cefc96fc6f4759c05"
seed=1
def draw(mod):
    global seed
    seed=seed*48271%2147483647
    return seed%mod
X,Y=[],[]
P=1009
for t in range(437):
    X.append([1]+[draw(P) for _ in range(12)])
    Y.append([1]+[draw(P) for _ in range(37)])
w={}
for j in range(62):
    for i in range(j*49//8,min(375,((j+1)*49+7)//8)):
        w[j,i]=1+draw(P-1)
assert [i for (j,i) in w if j==61]==[373,374]
want={("pairs","0"),("slice","373"),("slice","374"),("window","60")}
data={}
cur=None
with trace.open() as f:
    for line in f:
        if line.startswith("kernel "):
            cur=tuple(line.split()[1:])
        elif cur in want and line.startswith("mat basis "):
            _,_,m,n,*xs=line.split()
            m,n=int(m),int(n)
            assert len(xs)==m*n
            data[cur]=[list(map(int,xs[i*n:(i+1)*n])) for i in range(m)]
assert set(data)==want
n,fa,fb,fullB=[data[key] for key in (("pairs","0"),("slice","373"),("slice","374"),("window","60"))]
assert len(n)==494 and len(n[0])==57
assert len(fa)==len(fb)==57 and len(fa[0])==len(fb[0])==8
assert len(fullB)==52 and len(fullB[0])==3
b=fullB[44:52]
rows=json.loads(terminal.read_text())["rows"]
m=json.loads(terminal.read_text())["selectedMatrix"]
x,y=X[436],Y[436]
C=[[sum((y[j]*n[(r+1)*38+j][k] for j in range(38)) if r<12
        else (x[i]*n[i*38+(r-11)][k] for i in range(13)))%P for k in range(57)] for r in rows]
V=[[(w[61,373]*sum(fa[k][z]*b[z][j] for z in range(8)))%P if j<3
    else w[61,374]*fb[k][j-3]%P for j in range(11)] for k in range(57)]
assert [[sum(C[i][k]*V[k][j] for k in range(57))%P for j in range(11)] for i in range(11)]==m
def dg(a):
    flat=[x for row in a for x in row] if isinstance(a[0],list) else a
    return sha256(b"".join(x.to_bytes(2,"little") for x in flat)).hexdigest()
factors=dict(C=C,V=V,Fresh373=fa,Fresh374=fb,B60tail=b,minor=m,
    X436=x,Y436=y,weights=[w[61,373],w[61,374]],Nsha256=dg(n),B60sha256=dg(fullB))
(out/"terminal-factors.json").write_text(json.dumps(factors,sort_keys=True,separators=(",",":"))+"\n")
emit=lambda o: "#["+",".join(map(emit,o))+"]" if isinstance(o,list) else str(o)
s=(out/"TerminalFactors.template").read_text()
for key, data in dict(C=C,V=V,OLD=fa,NEW=fb,TAIL=b,MINOR=m,WOLD=w[61,373],WNEW=w[61,374]).items():
    s=s.replace("@"+key+"@",emit(data))
assert "@" not in s
(out/"BandD8TerminalFactors1141.lean").write_text(s)
print(json.dumps(dict(weights=factors["weights"], Csha256=dg(C),Vsha256=dg(V),Nsha256=dg(n),
    fresh373Sha256=dg(fa),fresh374Sha256=dg(fb),B60tailSha256=dg(b),B60sha256=dg(fullB),
    X436sha256=dg(x),Y436sha256=dg(y)),sort_keys=True))
