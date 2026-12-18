"""Read the pinned first paired receipt, not modular matrices."""
import json,sys,hashlib
from collections import Counter
from pathlib import Path
source=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(source).hexdigest()=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
p=json.loads(source)
n=p["a"]; edges=[0]
for c in p["owner_counts"]: edges.append(edges[-1]+c)
tot=Counter()
for g,r in enumerate(p["receivers"]):
 assert r["g"]==g
 head=set(range(edges[g],edges[g+1]))
 d=Counter()
 for s,v in enumerate(r["slots"]):
  units=list(v["completion"])
  combos=[]
  for t in v["tickets"]:
   units += [t["eval"]]+t["pure"]
   if t["combination"] is not None: combos.append(t["owner"])
  if not combos:
   assert len(units)==r["K"] and len(set(units))==r["K"]
   assert all(0<=j<p["rank"] and j not in head for j in units)
   d["unit"]+=1
  else:
   assert len(combos)==1
   tt=next(t for t in v['tickets'] if t['combination'] is not None)
   co=tt['combination']; i=tt['owner']; nxt=(i+1)%n
   core,q,_=p['data'][i]
   d0=p["owner_counts"][i]+p["owner_counts"][nxt]-p["b"]
   lo=edges[i]
   assert co["core"]==list(range(lo,lo+core))
   assert set(co["earlier"])==set(range(lo+core,tt['eval']))
   assert q<=d0<=core and co["dimension"]==d0-len(co["earlier"])
   assert len(units)==len(set(units))
   assert len(units)+co["dimension"]==r["K"]
   assert all(0<=j<p["rank"] and j not in head and j not in co["core"] for j in units)
   assert i!=g and nxt!=g
   assert p["owner_counts"][g]+p["owner_counts"][nxt]>=p["b"]
   assert {j for j in units if lo<=j<edges[i+1]}=={tt['eval'],*tt['pure']}
   d["successor_units"]+=int(any(edges[nxt]<=j<edges[nxt+1] for j in units))
   d["nested"]+=1
   d["multi_owner_nested"]+=int(len(set(combos))>1)
   d["multi_ticket_nested"]+=int(len(combos)>1)
 tot.update(d)
 print(g,dict(d))
print(dict(tot))
