"""Construct literal physical source group layouts for unique prior Q pair keys.
Arithmetic only, no rank checks/search. Distinct receiver specialization only.
"""
import json,csv
from pathlib import Path
D=Path(__file__).resolve().parent
X=json.loads((D/"FA-QR-bank-original-full.json").read_text())+json.loads((D/"FA-QR-bank-original-special.json").read_text())
bank={tuple(z["p"]):z for z in X}
assert len(bank)==804
def ceil(a,b):return -(-a//b)
def allocate(a,k,n,H,m,G,t,shared):
    q=max(1,ceil(G,m))
    q0=max(1,ceil(G+1-a,m-1)) if t and m>1 else 1 if t else q
    if shared:
        assert not t
        cap=k if q==1 else min(k,(a-1)//(q-1))
    else:cap=min(k,(a-q0)//q+1)
    total=k*n-H
    if not 0<=total<=n*cap:return
    cols=[]
    for col in range(n):
        d=min(cap,total);total-=d
        if d==0:cols.append([]);continue
        es=([q]+[max(q,2)]*(d-1)) if shared else ([q0]+[q]*(d-1))
        es[0]+=a+(d-1 if shared else 0)-sum(es)
        ts=([0]+[1]*(d-1)) if shared else [1]*d
        need=k-d
        for j in range(d):
            z=min(need,es[j]-ts[j]-(1 if shared else 0))
            assert z>=0
            ts[j]+=z;need-=z
        assert need==0
        # Target owner row 1 inside special group when t; all other
        # top coordinate rows remain distinct. Shared row choose 0.
        topseq=[1]+[i for i in range(k) if i!=1] if t else list(range(1 if shared else 0,k))
        nBottom=0; nTop=0; gs=[]
        for j,e in enumerate(es):
            bot=e-ts[j]-(1 if shared else 0)
            top=topseq[nTop:nTop+ts[j]];nTop+=ts[j]
            rows=range(k+nBottom,k+nBottom+bot);nBottom+=bot
            support=([0] if shared else [])+top
            good={(i,v) for i in list(rows)+support for v in range(m)}
            if t and 1 in top:good|={(i,0) for i in range(a)}
            fixed={(1,0)} if t else set()
            assert len(good-fixed)>=G
            gs.append({"bottom":list(rows),"topUnique":top,"topShared":0 if shared else None,"markedCol":False,"goodSizeBeyondFixed":len(good-fixed)})
        assert nBottom==a-k and nTop==k-int(shared)
        cols.append(gs)
    assert total==0
    return cols
def plan(p):
    a,k,n,H,s,m,G,t,same=p
    if same:return
    if t and k<2:return
    for shared in (False,True):
        if shared and t:continue
        if s:
            for H0 in range(k-1,min(a-1,H)+1):
                z=a-H0-1
                if z and G>2*m:continue
                cols=allocate(a,k,n-1,H-H0,m,G,t,shared)
                if cols is not None:
                    cols=[[{"bottom":[i],"topUnique":[],"topShared":None,"markedCol":True,"goodSizeBeyondFixed":2*m} for i in range(k,k+z)]]+cols
                    break
            else:continue
        else:
            cols=allocate(a,k,n,H,m,G,t,shared)
            if cols is None:continue
        assert len(cols)==n
        nr=sum(map(len,cols))
        assert nr+(a-k)*(n-s)==a*n-H-s
        assert nr==bank[p]["dprime"]
        return {"mode":"shared" if shared else "private","columns":cols}
plans=[];res=[]
for p,v in sorted(bank.items(),key=lambda z:z[1]["index"]):
    x=plan(p)
    if x:plans.append({"p":p,"index":v["index"],**x})
    else:res.append({"p":p,"index":v["index"],"columns":v["columns"]})
from collections import Counter
out={"scope":len(bank),"distinctPlanned":len(plans),"private":sum(x["mode"]=="private" for x in plans),"shared":sum(x["mode"]=="shared" for x in plans),"otherDistinct":sum(not x["p"][-1] for x in res),"same":sum(x["p"][-1] for x in res),"remainingProjectedColumns":sum(x["columns"] for x in res),"plannedGroups":sum(sum(map(len,x["columns"])) for x in plans),"formalProof":False}
(D/"QRDistinctGroupPlan2039.json").write_text(json.dumps(plans,separators=(',',':'))+'\n')
(D/"QRDistinctGroupRemaining2039.json").write_text(json.dumps(res,separators=(',',':'))+'\n')
(D/"QRDistinctGroupPlanSummary2039.json").write_text(json.dumps(out,indent=2)+'\n')
print(out)
