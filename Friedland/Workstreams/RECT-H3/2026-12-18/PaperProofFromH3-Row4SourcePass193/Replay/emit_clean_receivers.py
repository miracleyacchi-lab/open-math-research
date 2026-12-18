#!/usr/bin/env python3
"""Emit data only for one pinned NEAR12 single-ticket format.

The arrays use the original receipt order. Lean still must certify order,
slot, frame, ownership and genuine origins; this script never proves rank.
"""
import argparse,json,sys,os
sys.path.insert(0,os.environ.get("H3_RECEIPT_TOOLS","PinnedCoverage"))
from pathlib import Path
from audit import audit,load_audit_banks
from batch_inputs import split_receipt
from paired_roster_catalog155 import read_pin,receipts
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("repo")
p.add_argument("a",type=int)
p.add_argument("b",type=int)
p.add_argument("c",type=int)
p.add_argument("--receiver",type=int,help="emit only one receiver, retaining the common format metadata")
z=p.parse_args()
src,cases,ns=read_pin(z.repo)
case=(z.a,z.b,z.c-(z.a+z.b-2))
if case not in cases: p.error("not in the pinned paired catalog")
T=receipts(src,*case,ns)
code=load_audit_banks(Path(sys.path[0])/"audit_banks.py")
result=audit(T,code,split_receipt)
if set(result["gaps"])-{"terminal_pure"}:
 p.error("this emitter does not handle multiple tickets or unknown pure origins")
affected={row[0] for row in result["multi"]}
a,b,c,r=(T[k] for k in ("a","b","c","rank"))
M=T["owner_counts"]
start=[sum(M[:i]) for i in range(a)]
owner={start[i]+j:i for i in range(a) for j in range(M[i])}
G=dict(D=T,a=a,b=b,r=r,M=M,A=start,owner=owner)
exec(code,G)
make=G["make"]
out=[]
for g,R in enumerate(T["receivers"]):
 if g in affected: continue
 slots=[];banks=[]
 for j,S in enumerate(R["slots"]):
  columns=[dict(m=m,e=m,owner=owner[m]) for m in S["completion"]]
  for t in S["tickets"]:
   e,o=t["eval"],t["owner"]
   columns.append(dict(m=e,e=e,owner=o))
   columns.extend(dict(m=m,e=e,owner=o) for m in t["pure"])
   if t["combination"]:
    q=T["data"][o][0]; idx=e-start[o]-q
    k=t["combination"]["dimension"]
    banks.append(dict(slot=j,donor=o,tailIndex=idx,**make(g,S,t)))
    columns.extend(dict(m=None,e=e,owner=o,survivor=j0) for j0 in range(idx,idx+k))
  assert len(columns)==R["K"]
  slots.append(columns)
 rec=split_receipt(T,banks,g)
 rec.pop('shapes')
 for j,column in enumerate(slots):
  first=[x["m"] for x in column]
  choice=rec["decode"][j]
  if choice.startswith(".inl "):
   assert first==rec["unit_labels"][int(choice.split()[1])]
  else:
   bank=rec["bank_specs"][int(choice.split()[1])]
   A0,A1,_=bank["starts"]
   orig=[A0+x for x in bank["u"]]+[None]*len(bank["v"])+bank["o"]+[A1+x for x in bank["i"]]
   assert len(orig)==len(first)
   assert all(first[k]==v for k,v in zip(bank["order"],orig))
 out.append(dict(receiver=g,columns=slots,**rec))
data={k:T[k] for k in ("commit","python_sha256","a","b","c","rank","owner_counts","data","offset")}
if z.receiver is not None:
 if not 0<=z.receiver<a: p.error("receiver outside the first axis")
 out=[rec for rec in out if rec["receiver"]==z.receiver]
 if not out:p.error("selected receiver contains a two-ticket seat")
data.update(start=start,receivers=out,shapeAudit=result,affected_receivers=sorted(affected))
print(json.dumps(data,separators=(",",":"),sort_keys=True))
