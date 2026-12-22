"""Order only the reported original P37 frontier by exact recorded import edges."""
import csv, collections, pathlib, sys
p,q,out=map(pathlib.Path,sys.argv[1:])
def load(f):
 return list(csv.DictReader(f.open(),delimiter='\t'))
known={r['module']:r for r in load(p)}
front=load(q)
g={k:set(r['immediate_imports'].split(','))-{''} for k,r in known.items()}
g.setdefault('OfficialD2AfterG290203',set())
rev=collections.defaultdict(set)
for r in front:
 for user in r['direct_incoming_importers'].split(','):
  if user:g.setdefault(user,set()).add(r['module'])
for u,parents in g.items():
 for v in parents:rev[v].add(u)
root='OfficialD2AfterG290203'
with out.open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n')
 w.writerow(('frontier','reported_reverse_ancestors','seen_reverse_ancestors','shortest_recorded_route_to_P37','actual_p37_second_consumer'))
 for r in front:
  v=r['module']; work=collections.deque([(v,)]); seen={v}; route=None
  while work:
   walk=work.popleft()
   if walk[-1]==root and route is None:route=walk
   for u in sorted(rev[walk[-1]]-seen):
    seen.add(u);work.append((*walk,u))
  w.writerow((v,r['reverse_ancestors_on_original_root'],len(seen)-1,' → '.join(route) if route else 'unresolved graph edge','p37_second_remaining_0203' if route else 'not yet evidenced'))
