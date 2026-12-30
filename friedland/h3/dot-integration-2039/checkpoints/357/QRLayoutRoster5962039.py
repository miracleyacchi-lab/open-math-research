"""Assemble exactly the frozen QR596 key roster and prior Q layouts/bank IDs.
No numerical matrix generation, inversion, rank search, or theorem claim.
"""
import json,csv,hashlib,os
from pathlib import Path
W=Path(os.environ.get("H3_RESTORE_WORKSPACE",Path(__file__).resolve().parent.parent))
D=Path(__file__).resolve().parent
keyfile=W/"h3-dot-integration-candidates/qr-native-roster596-source2039/literal-keys-596.tsv"
bankfile=W/"h3-dot-parent-restores/H3_V24_Direct1146/numeric/ranksQ.csv"
cellfile=D/"FA-QR-local-cells.json"
markkey=lambda z:tuple(z[x] for x in ("a","b","c","r","k"))
prior={markkey(z):z for z in json.loads(cellfile.read_text())}
assert len(prior)==594
special={(23,37,111,559,8):[(4,34)]*3+[(5,38)]*5,
         (24,37,115,587,8):[(4,35)]*3+[(5,39)]*4+[(5,40)]}
bank={tuple(map(int,(d[x] for x in ("a","k","n","H","s","m","G","t","same")))):(i,d)
      for i,d in enumerate(csv.DictReader(bankfile.open()))}
assert len(bank)==1909
keys=[{x:int(y) for x,y in d.items()} for d in csv.DictReader(keyfile.open(),delimiter="\t")]
assert len(keys)==len({markkey(d) for d in keys})==596
assert {markkey(d) for d in keys}==set(prior)|set(special)
layouts=[]; selected={}
for z in keys:
    key=markkey(z); a,b,c,r,k=key
    if key in special:
        blocks=[(n,H,1) for n,H in special[key]]
        tableidx=None
    else:
        v=prior[key]; aa,kk,n,H,l,h,u,G=v["row"]
        assert (aa,kk)==(a,k)
        blocks=[(n,H,1)]*k+[(l,h,0)]*v["x"]+[(u,G,0)]*v["y"]
        tableidx=v["tableIndex"]
    assert all(n>0 and 0<H<=a*n-s for n,H,s in blocks)
    assert len(blocks)>=k and all(s==(i<k) for i,(_,_,s) in enumerate(blocks))
    assert sum(n for n,H,s in blocks)==b and sum(H for n,H,s in blocks)==a*b-r
    assert sum(a*n-H-s for n,H,s in blocks)==r-k
    pairs=[]
    for i,(n,H,s) in enumerate(blocks):
        line=[]
        for j,(m,G,t) in enumerate(blocks):
            p=(a,k,n,H,s,m,G,t,int(i==j))
            bankidx,v=bank[p]
            assert int(v["rank"])==int(v["columns"])==int(v["dprime"])*G
            assert int(v["dprime"])==k*n-H+s*(a-k-1)
            line.append(bankidx)
            selected[p]=bankidx
        pairs.append(line)
    if key in prior:
        actual={','.join(map(str,(a,k,n,H,s,m,G,t,int(i==j))))
          for i,(n,H,s) in enumerate(blocks) for j,(m,G,t) in enumerate(blocks)}
        assert actual==set(prior[key]["pairs"])
    layouts.append({**z,"tableIndex":tableidx,"blocks":[{"width":n,"height":H,"marked":s,"ordinary":a*n-H-s} for n,H,s in blocks],"pairBankIndex":pairs})
assert len(selected)==804
from collections import Counter
summary={"schema":"QRLayoutRoster5962039","formalProof":False,"description":"Exact metadata layout + physical ordered bank keys only; old numeric rank is not Lean proof",
 "sha256":{str(f.relative_to(W)):hashlib.sha256(f.read_bytes()).hexdigest() for f in (keyfile,bankfile,cellfile)},
 "formats":len(layouts),"tableFormats":len(prior),"specialFormats":len(special),"distinctPairs":len(selected),
 "samePairs":sum(p[-1] for p in selected),"notSamePairs":sum(not p[-1] for p in selected),
 "orderedInstances":sum(len(z["blocks"])**2 for z in layouts),"blocks":sum(len(z["blocks"]) for z in layouts),
 "maxBlocks":max(len(z["blocks"]) for z in layouts),"pairProjectedColumns":sum(int(bank[p][1]["columns"]) for p in selected)}
(D/"QRLayoutRoster5962039.json").write_text(json.dumps(layouts,separators=(',',':'))+'\n')
(D/"QRLayoutRoster596Summary2039.json").write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
