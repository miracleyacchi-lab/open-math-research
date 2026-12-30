#!/usr/bin/env python3
import argparse,json,hashlib
from pathlib import Path
from collections import defaultdict
p=argparse.ArgumentParser();p.add_argument('graph',type=Path);p.add_argument('plan',type=Path);p.add_argument('roots',type=Path);n=p.parse_args();nodes={};gens={};edges=defaultdict(set);fams=[]
assert hashlib.sha256(n.graph.read_bytes()).hexdigest()=='bd388576474b703f4ac415dd7faf4ce59b14ad978b1cdef50638f081de5d4082'
assert hashlib.sha256((n.plan/'SOURCE.sha256').read_bytes()).hexdigest()=='eb50d9b6e1b7850c605a64cd85148a8dbbc973ad23d6a39d078416f6866c7fa6'
for l in (n.plan/'SOURCE.sha256').read_text().splitlines():
 h,f=l.split('  ',1);assert hashlib.sha256((n.plan/f).read_bytes()).hexdigest()==h
for l in n.graph.read_text().splitlines():
 r=l.split('\t');t=r[0]
 if t=='NODE':assert r[1] not in nodes;nodes[r[1]]=r
 elif t=='GEN':assert r[1] not in gens;gens[r[1]]=r
 elif t=='EDGE':edges[r[1]].add(r[2])
 elif t=='FAMILY':edges[r[1]].add(r[2]);edges[r[2]].add(r[1]);fams.append((r[1],r[2]))
assert len(nodes)==948 and len(gens)==18 and not nodes.keys()&gens.keys();assert len(set(r[2] for r in list(nodes.values())+list(gens.values())))==966
all_stages={};prior=set();summary=[]
for d in sorted(n.plan.glob('stage-*')):
 stage=int(d.name.rsplit('-',1)[1]);selected=set((d/'expected-new.txt').read_text().splitlines());generated=set((d/'generated-extras.txt').read_text().splitlines());roots=set((d/'roots.txt').read_text().splitlines());assert selected<=nodes.keys() and generated<=gens.keys() and not (selected|generated)&prior;assert roots<=selected
 for name in selected|generated:assert name not in all_stages;all_stages[name]=stage
 seen=set();todo=list(roots)
 while todo:
  v=todo.pop()
  if v in seen or v in prior:continue
  assert v in selected,('forward',v);seen.add(v);todo+=list(edges[v])
 assert seen==selected
 for name in selected:assert edges[name]<=selected|prior
 for name in generated:assert gens[name][3] in selected
 assert len(set((nodes.get(name) or gens[name])[2] for name in selected|generated))==len(selected|generated)
 prior|=selected|generated
 summary.append({'stage':stage,'selected':len(selected),'generated':len(generated),'roots':len(roots),'all_stage_roots_exactly_cover':True})
assert prior==nodes.keys()|gens.keys();assert all(all_stages[a]==all_stages[b] for a,b in fams)
actualroots=n.roots.read_text().splitlines();seen=set();todo=list(actualroots)
while todo:
 name=todo.pop()
 if name in seen:continue
 seen.add(name);todo+=list(edges[name])
assert seen==nodes.keys()
print(json.dumps({'status':'Independent actual raw graph/combinatorial plan audit PASS; no Lean or selected proof check','selected':len(nodes),'generated':len(gens),'all_global_normalized_unique':966,'family_links':len(fams),'root_placement':{name:all_stages[name] for name in actualroots},'stages':summary},indent=2))
