#!/usr/bin/env python3
"""Pinned NEAR12 paired residual catalog: actual row incidence and seat data.
No linear independence or GridSpan beyond the arithmetic is claimed."""
from collections import Counter
import hashlib
import json
import subprocess

P="Friedland/Workstreams/RECT-H3/2026-12-16/twelve-sixtyfive-and-seam-atlas"
PIN="1660eff1a996e3ec08a68beabc19a621409667b0"
def read_pin(repo):
    script=subprocess.check_output(["git","-C",repo,"show",f"{PIN}:{P}/near12.py"])
    logs=subprocess.check_output(["git","-C",repo,"show",f"{PIN}:{P}/near12.log"])
    data=[json.loads(l) for l in logs.splitlines() if l.strip()]
    cases=[(p["a"],b,t) for p in data for b,t in p["fail"] if t>15]
    assert len(cases)==len(set(cases))==102
    ns={}
    exec(compile(script,"near12.py","exec"),ns)
    return script, cases, ns

def receipts(script, a,b,t, ns):
    c=a+b-2+t
    M,K,d,e,X=ns["graph"](a,b,t);R=sum(M)
    off,records=ns["proposal"](a,b,t)
    ns["validate"](a,b,t,off,records)
    start=[sum(M[:i]) for i in range(a)]
    owner={start[i]+j:i for i in range(a) for j in range(M[i])}
    def label(i,j):
        assert j<M[i]
        return start[i]+j
    # Per evaluation: (owner, actual label, list of pure middle labels,
    # core component (zero or entire exact support and dimension)).
    groups=[[None,None,None] for _ in range(a)]
    minCondition=[]
    for i,(k,q,mask) in enumerate(records):
        p=k+q;j=d[i]
        g0=(i+off)%a;g1=(g0+1)%a
        assert i not in [g0,g1] and (i+1)%a not in [g0,g1]
        sheets=[[dict(owner=i, eval=label(i,v), pure=[],combination=None) for v in range(p)] for g in (g0,g1)]
        for v in range(k):
            for m in range(j+1):
                if m==v or (v>=j and m==j):continue
                sheets[(mask>>min(m,v))&1][v]["pure"].append(label(i,m))
        for h in range(q):
            for ih in range(h):
                sheets[(mask>>(k+ih))&1][k+h]["pure"].append(label(i,k+ih))
            ccol=(mask>>(k+h))&1
            sheets[ccol][k+h]["combination"]=dict(core=[label(i,m) for m in range(k)],
                earlier=[label(i,k+hh) for hh in range(h)],dimension=j-h)
            assert M[(i+1)%a]>=K[(g0,g1)[ccol]]
            minCondition.append(M[(i+1)%a]-K[(g0,g1)[ccol]])
        groups[g0][0]=sheets[0];groups[g1][1]=sheets[1]
        groups[g0][2]=[dict(owner=i,eval=label(i,v),pure=[label(i,m) for m in
            [x for x in range(p,p+j+1) if x!=v][:j]],combination=None)
            for v in range(p,M[i])]
    def w(t):
        return 1+len(t["pure"])+(t["combination"]["dimension"] if t["combination"] else 0)
    def guard(t):
        return (len(t["combination"]["core"])-t["combination"]["dimension"]) if t["combination"] else 0
    receipts=[]
    for g in range(a):
        slots=[[] for _ in range(e[g])]
        for group in groups[g]:
            assert group is not None and len(group)<=e[g]
            dest=sorted(range(e[g]),key=lambda s:(sum(w(t) for t in slots[s]),s))
            ts=sorted(group,key=lambda t:(-w(t),t["eval"]))
            for s,ticket in zip(dest,ts):slots[s].append(ticket)
        ext={j for j in owner if owner[j] not in (g,(g-1)%a)}
        labels=[t["eval"] for v in slots for t in v]
        assert len(set(labels))==len(labels) and set(labels)<=ext
        candidates=iter(sorted(ext-set(labels)))
        loads=[sum(w(t) for t in v) for v in slots]
        assert all(l<=K[g] for l in loads)
        derivatives=sum(loads)-len(labels)
        assert derivatives>=X[g]
        extras=[list(next(candidates) for _ in range(K[g]-l)) for l in loads]
        guard_min=min(K[g]-sum(w(t)+guard(t) for t in v) for v in slots)
        for k,slot in enumerate(slots):
            supports=[set() for _ in range(a)]
            for rid in extras[k]:
                supports[owner[rid]].add(rid)
            for t in slot:
                comb=set(t["combination"]["core"]) if t["combination"] else set()
                earlier=set(t["combination"]["earlier"]) if t["combination"] else set()
                pure=set(t["pure"])
                assert t["eval"] not in pure and t["eval"] not in comb and not pure&comb
                if comb: assert pure<=earlier and len(comb)>=t["combination"]["dimension"]
                t0=comb|pure|{t["eval"]}
                assert not (supports[t["owner"]] & t0)
                assert t0<=ext
                supports[t["owner"]]|=t0
            assert K[g]==sum(w(t) for t in slot)+len(extras[k])
        receipts.append(dict(g=g,N=len(ext),e=e[g],K=K[g],X=X[g],reserved=len(labels),
            derivatives=derivatives,ordinary_completion=sum(map(len,extras)),guard_on_actual_seats_min=guard_min,
            slots=[dict(tickets=ts,completion=more) for ts,more in zip(slots,extras)]))
    result=dict(commit=PIN,python_sha256=hashlib.sha256(script).hexdigest(),a=a,b=b,c=c,
        rank=R,owner_counts=M,degree=d,offset=off,data=records,
        reverse_conditioning_margin_min=min(minCondition),receivers=receipts)
    return result
