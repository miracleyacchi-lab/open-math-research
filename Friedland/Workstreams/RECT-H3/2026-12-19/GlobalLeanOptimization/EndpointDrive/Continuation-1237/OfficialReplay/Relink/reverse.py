import csv, collections
from pathlib import Path
root=Path('h3-publish-1207/OfficialReplay/FinalUnion')
with (root/'P38-SELECTED.tsv').open() as f:
 d={r['module']:r['immediate_imports'].split(',') for r in csv.DictReader(f,delimiter='\t') if r['kind']=='research'}
with (root/'P38-FRONTIER.tsv').open() as f:
 frontier={r['module']:r for r in csv.DictReader(f,delimiter='\t')}
target='OfficialD242772AfterP370203'
d[target]=['OfficialD2AfterG290203','GF5ShardF42772Grid']
rev=collections.defaultdict(set)
for b,aa in d.items():
 for a in aa: rev[a].add(b)
def reach(g, ss):
 seen=set(ss); todo=list(ss)
 while todo:
  for n in g.get(todo.pop(),()):
   if n not in seen: seen.add(n);todo.append(n)
 return seen
eligible=reach(d,[target])
affected=reach(rev,frontier)&eligible
both={'EarlyThirdAnalyticBalance100','EarlyThirdReceiverCeiling100','ThirdGridReceiptBridgeNext'}
print('affected',len(affected),'known divergent seeds',len(reach(rev,both)&eligible))
print('reachable', len(eligible), '; selected research',len(set(d)&eligible))
for a in sorted(frontier):
 rr=reach(rev,[a])&eligible
 layer={a}
 levels=[]
 while layer and target not in layer:
  layer=set().union(*(rev[n] for n in layer));levels+= [layer]
 print(a,len(rr),len(levels) if target in layer else 'unreachable')
for a in sorted(affected): print(a,','.join(sorted(set(d.get(a,[]))&affected)))
