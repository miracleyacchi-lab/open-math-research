#!/usr/bin/env python3
"""Screen specific order-preserving G29 transports on frozen numeric inputs.

No pivots/moments/determinants of the target matrices are generated. No result
from this script is a Lean witness. Bank labels below are LOCAL 0..1102 in the
fixed physical leading order; a different geometric relabeling is not tested.
"""
import csv
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

root = Path(sys.argv[1])
archive = root / "arithmetic-input"
P = 1009
ids = ["010","011","230","231","450","451","670","671"]

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def match_parent_pin(f):
    key = str(f.relative_to(root))
    known = dict((s.lstrip("*").removeprefix("./"), h) for h,s in
        (line.split(maxsplit=1) for line in (root/"SHA256SUMS").read_text().splitlines()))
    assert known[key] == sha(f), key

def comps(edges, idxrows, idxcols):
    """Components of the bipartite support graph, independent permutations."""
    edges = list(edges)
    g = {('r',i): set() for i in idxrows} | {('c',j): set() for j in idxcols}
    for i,j in edges:
        u,v=('r',i),('c',j)
        g[u].add(v);g[v].add(u)
    unseen=set(g)
    n=0
    while unseen:
        todo=[unseen.pop()]
        n+=1
        while todo:
            v=todo.pop()
            for z in g[v]&unseen:
                unseen.remove(z)
                todo.append(z)
    return n


banks = {}
for key in ids:
    i,j,s=map(int,key)
    fs=archive/f"split_{i}_{j}_{s}.json"
    fp=archive/f"physical_{i}{j}.json"
    match_parent_pin(fs);match_parent_pin(fp)
    d=json.loads(fs.read_text()); ph=json.loads(fp.read_text())
    lead={(a-1103*s,b-1104*s):z%P for a,b,z in ph["entries"]
        if 1103*s<=a<1103*(s+1) and 1104*s<=b<1104*s+1103 and z%P}
    R,C=d["row_to_bank"],d["col_to_bank"]
    assert len(set(R))==len(set(C))==d["n"]
    assert all(0<=i<1103 for i in R+C)
    tail={(R[a],C[b]):lead[R[a],C[b]] for a,b,z in d["raw_entries"]}
    assert all(tail[R[a],C[b]]==z for a,b,z in d["raw_entries"])
    assert all(tail[R[a],C[b]]*d["D"][b]%P==z for a,row in enumerate(d["rows"]) for b,z in row)
    rset,cset=set(R),set(C)
    assert len(tail)==sum(a in rset and b in cset for a,b in lead)
    banks[key]=(lead, set(R), set(C), tail, comps(tail,R,C),sha(fs))

o=Path(sys.argv[2]);o.mkdir(parents=True,exist_ok=True)
with (o/"G29-BANK-SUPPORT.tsv").open("w") as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n")
    w.writerow(["bank","leading_nnz","residual_nnz","residual_bipartite_components","split_source_sha256"])
    for k,(a,r,c,t,cn,h) in banks.items(): w.writerow([k,len(a),len(t),cn,h])

with (o/"G29-ORDERED-TRANSPORT.tsv").open("w") as f, (o/"G29-DIAGONAL-LOWER-BOUND.tsv").open("w") as d, (o/"G29-SCALE-ROBUST-MINOR.tsv").open("w") as efile:
    w=csv.writer(f,delimiter="\t",lineterminator="\n")
    v=csv.writer(d,delimiter="\t",lineterminator="\n")
    e=csv.writer(efile,delimiter="\t",lineterminator="\n")
    w.writerow(["bank_A","bank_B","shared_row_labels","shared_col_labels","leading_support_xor","residual_support_xor_on_common_labels","A_residual_labels_subset_of_B","B_residual_labels_subset_of_A","unscaled_diff_rank_lower_bound_on_common_labels","scale_robust_diff_rank_lower_bound"])
    v.writerow(["bank_A","bank_B","row_label","col_label","nonzero_entry_mod1009"])
    e.writerow(["bank_A","bank_B","row_label","col_label","which_bank_nonzero"])
    for a,b in combinations(ids,2):
        A,ra,ca,ta,_,_=banks[a]
        B,rb,cb,tb,_,_=banks[b]
        rr,cc=ra&rb,ca&cb
        ar={e:z for e,z in ta.items() if e[0] in rr and e[1] in cc}
        br={e:z for e,z in tb.items() if e[0] in rr and e[1] in cc}
        diff={e:(ar.get(e,0)-br.get(e,0))%P for e in ar.keys()|br.keys()
              if ar.get(e,0)!=br.get(e,0)}
        selected=[]
        for (i,j),z in sorted(diff.items()):
            if all(i!=x and j!=y and (i,y) not in diff and (x,j) not in diff for x,y,_ in selected):
                selected.append((i,j,z))
        assert all((i,j) not in diff for m,(i,_,_) in enumerate(selected)
            for l,(_,j,_) in enumerate(selected) if m!=l)
        union=ar.keys()|br.keys()
        exclusive=ar.keys()^br.keys()
        robust=[]
        for i,j in sorted(exclusive):
            if all(i!=x and j!=y and (i,y) not in union and (x,j) not in union for x,y in robust):
                robust.append((i,j))
        assert all((i,j) not in union for m,(i,_) in enumerate(robust)
                   for l,(_,j) in enumerate(robust) if m!=l)
        w.writerow([a,b,len(rr),len(cc),len(A.keys()^B.keys()),len(exclusive),
                    int(ra<=rb and ca<=cb),int(rb<=ra and cb<=ca),len(selected),len(robust)])
        e.writerows([a,b,i,j,"A" if (i,j) in ar else "B"] for i,j in robust)
        v.writerows([a,b,i,j,z] for i,j,z in selected)
