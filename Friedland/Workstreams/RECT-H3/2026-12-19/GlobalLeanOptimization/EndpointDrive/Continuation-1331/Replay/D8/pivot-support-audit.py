"""Count support of the existing pinned trace, not proof of physical invertibility."""
from collections import defaultdict,Counter
from pathlib import Path
import hashlib,json,sys
file=Path(sys.argv[1])
digest=hashlib.sha256(file.read_bytes()).hexdigest()
assert digest=="9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830"
data={}
for line in file.open():
    tok=line.split()
    if tok[0]=="kernel":
        group,j=tok[1],int(tok[2])
        d=data[group,j]={"pivot":[],"elim":0}
    elif tok[:2]==["mat","input"]:
        d["rows"],d["cols"]=map(int,tok[2:4])
        d["flat"]=list(map(int,tok[4:]))
        assert len(d["flat"])==d["rows"]*d["cols"]
    elif tok[0]=="pivot":
        d["pivot"].append(int(tok[2]))
    elif tok[0]=="elim":
        d["elim"]+=1
tot=defaultdict(Counter)
examples={}
for (k,j),d in data.items():
    if (k,j)==("window",61): continue
    r,n,vs,p=d["rows"],d["cols"],d["flat"],d["pivot"]
    assert len(p)==r and len(set(p))==r
    a=[{h for h,jj in enumerate(p) if vs[i*n+jj] != 0} for i in range(r)]
    def reachable(graph):
        seen={0}; todo=[0]
        while todo:
            new=graph[todo.pop()]-seen; seen.update(new); todo.extend(new)
        return len(seen)
    rev=[set() for i in range(r)]
    for i,es in enumerate(a):
        for h in es: rev[h].add(i)
    s=sum(map(len,a))
    strong=reachable(a)==reachable(rev)==r
    tot[k].update(nblocks=1,pivot_entries=r*r,pivot_nonzero=s,
                  eliminated_row_operations=d["elim"],fully_strong_support=int(strong))
    if j==0:
        examples[k]={"pivot":r,"total_cols":n,"pivot_nonzero":s,
                     "pivot_entries":r*r,"min_row_support":min(map(len,a)),
                     "max_row_support":max(map(len,a)),"strong":strong,"elimination_updates":d["elim"]}
print(json.dumps({"status":"numeric shape/support audit, not a Lean receipt",
                  "trace_sha256":digest,"summary":tot,"first":examples},indent=2))
