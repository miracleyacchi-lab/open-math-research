from pathlib import Path
from collections import defaultdict,deque
import csv
R=Path.cwd();D=R/'h3-root-1741/DeclDeps'
t={x['module']:x for x in csv.DictReader((R/'h3-scope-1702/P37-NATIVE-SELECTED.tsv').open(),delimiter='\t')}
r={x['module']:x for x in csv.DictReader((D/'P37-DECLARATION-REACH.tsv').open(),delimiter='\t')}
need={(m,n) for m,n in (l.rstrip('\n').split('\t') for l in (D/'P37-REQUIRED-NAMES.tsv').open())}
used={m for m,n in need}; removed=set(r)-used
providers=defaultdict(set); records=defaultdict(dict); reverse=defaultdict(set)
for f in D.glob('Batch-*.raw'):
 for l in f.open():
  a=l.rstrip('\n').split('\t')
  if a[0]!='D':continue
  _,m,n,k,ty,v=a
  deps=set(filter(None,(ty+','+v).split(',')))
  providers[n].add(m); records[m][n]=(k,deps)
  for d in deps:reverse[d].add((m,n))
dead={(m,n) for m in removed for n in records[m]}
queue=deque(n for n,mods in providers.items() if all((m,n) in dead for m in mods))
seen=set(queue)
while queue:
 x=queue.popleft()
 for m,n in reverse[x]:
  if (m,n) in dead:continue
  assert (m,n) not in need,(x,m,n)
  dead.add((m,n))
  if n not in seen and all((p,n) in dead for p in providers[n]):seen.add(n); queue.append(n)
# import-edge pruning for removed module: replace by direct surviving immediate imports recursively.
# Standard root edges retained. If a module had affected declarations or dead direct deps, generate new source.
def surviving_children(n,trail=frozenset()):
 if n not in removed:return {n} if n else set()
 assert n not in trail,n
 return set().union(*(surviving_children(k,trail|{n}) for k in t[n]['immediate_imports'].split(',') if k))
affected={}
for m in sorted(used):
 old=set(filter(None,t[m]['immediate_imports'].split(',')));new=set().union(*(surviving_children(k) for k in old));lost={n for n in records[m] if (m,n) in dead}
 if old!=new or lost:
  affected[m]=(old,new,lost)
print('removed modules',len(removed),'affected live modules',len(affected),'dead declarations',len(dead),'dead from live',sum(len(x[2]) for x in affected.values()))
with (D/'PROPOSED-PRUNED-RAIL.tsv').open('w') as f:
 print('module\tretained\tdeleted\told_bytes\tremoved_imports\tnew_imports\tstatus',file=f)
 for m,(old,new,lost) in affected.items():
  print(m,len(records[m])-len(lost),len(lost),r[m]['object_bytes'],','.join(sorted(old-new)),','.join(sorted(new-old)),'candidate only: needs actual kernel checking and source/instance audit',sep='\t',file=f)
for m,(old,new,lost) in sorted(affected.items(),key=lambda p:(int(r[p[0]]['object_bytes'])),reverse=True)[:25]:
 print(m,len(records[m])-len(lost),len(lost),round(int(r[m]['object_bytes'])/1048576,3),'edges',','.join(sorted(old-new)))
with (D/'RETAINED-PRUNED-RAIL.tsv').open('w') as f:
 for m in sorted(affected):
  for n in sorted(records[m]):
   if (m,n) not in dead:print(m,n,sep='\t',file=f)
