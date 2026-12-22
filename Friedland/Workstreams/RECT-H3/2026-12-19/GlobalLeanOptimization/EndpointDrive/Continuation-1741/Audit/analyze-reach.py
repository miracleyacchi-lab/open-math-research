from pathlib import Path
from collections import defaultdict,Counter,deque
import csv,json
R=Path.cwd();D=R/'h3-root-1741/DeclDeps'
table={x['module']:x for x in csv.DictReader((R/'h3-scope-1702/P37-NATIVE-SELECTED.tsv').open(),delimiter='\t')}
s={n:x for n,x in table.items() if x['header_source']!='standard boundary'}
maps=defaultdict(list); counts=Counter(); read=set(); bad=[]
for f in sorted(D.glob('Batch-*.raw')):
 for l in f.open():
  z=l.rstrip('\n').split('\t')
  if z[0]=='M':read.add(z[1])
  if z[0]!='D': continue
  if len(z)!=6:bad.append((f.name,z[:3])); continue
  _,mod,n,k,ty,v=z
  counts[mod]+=1
  maps[n].append((mod,k,tuple(filter(None,ty.split(','))),tuple(filter(None,v.split(',')))))
assert not bad,bad[:3]
assert set(s)==read,(len(s),len(read),set(s)-read)
print('research modules',len(s),'decls',sum(counts.values()),'unique names',len(maps),'duplicates',sum(len(v)>1 for v in maps.values()))
seeds=['RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203','RectangularH3.Backwards107.p37_second_remaining_0203','RectangularH3.Backwards107.valid_fixed_d2_42566_0203']
def walk(roots):
 q=deque(roots);seen=set();missing=set();per=defaultdict(set)
 while q:
  n=q.popleft()
  if n in seen: continue
  seen.add(n)
  if n not in maps:
   missing.add(n);continue
  for m,k,t,v in maps[n]:
   per[m].add(n)
   q.extend(t);q.extend(v)
 return seen,missing,per
seen,foreign,per=walk(seeds)
print('all research declarations reached',sum(map(len,per.values())), 'research used modules',len(per),'no directly referenced declaration',len(set(s)-set(per)), 'standard/external names',len(foreign))
with (D/'P37-DECLARATION-REACH.tsv').open('w') as o:
 print('module\ttotal_declarations\treachable_declarations\tobject_bytes\tpolicy',file=o)
 for m in sorted(s):
  p=R/s[m]['object_path']
  print(m,counts[m],len(per.get(m,set())),p.stat().st_size,'proof-term reach, not import or source elaboration guarantee',sep='\t',file=o)
with (D/'P37-REQUIRED-NAMES.tsv').open('w') as o:
 for m,names in sorted(per.items()):
  for n in sorted(names):print(m,n,sep='\t',file=o)
(D/'P37-EXTERNAL-NAMES.txt').write_text('\n'.join(sorted(foreign))+'\n')
with (D/'P37-DECLARATION-REACH-SUMMARY.txt').open('w') as o:
 print(f'{len(s)} research modules, {sum(counts.values())} declaration records, {len(maps)} distinct names; {len(per)} modules with at least one referenced declaration, {sum(map(len,per.values()))} reached declaration records; {len(foreign)} standard/external names beyond scanned research modules.',file=o)
 unused=set(s)-set(per)
 mb=lambda names:sum((R/s[m]['object_path']).stat().st_size for m in names)/2**20
 print(f'{len(unused)} modules with no directly referenced declaration, {mb(unused):.3f} raw MiB. Not yet a valid import reduction; may require kernel replay and extension dependencies.',file=o)
 for n in ('GF5ShardF42566Grid','HigherWideSqrtScope1828','Case3aLocalAbstract0848','P36ExactD2AfterG290203'):
  # module import reach, restrict to research for exact size and declaration counts.
  visited=set();todo=[n]
  while todo:
   m=todo.pop()
   if m in visited or m not in table:continue
   visited.add(m)
   if table[m]['header_source']!='standard boundary':todo.extend(i for i in table[m]['immediate_imports'].split(',') if i)
  sub=visited&set(s); un=sub-set(per)
  print(f'{n}: import closure {len(sub)} research, no referenced declarations globally {len(un)} ({mb(un):.3f} raw MiB).',file=o)
 print('Largest no-reference candidates:',file=o)
 for m in sorted(unused,key=lambda n:(R/s[n]['object_path']).stat().st_size,reverse=True)[:25]:
  print(m,counts[m],(R/s[m]['object_path']).stat().st_size,sep='\t',file=o)
print((D/'P37-DECLARATION-REACH-SUMMARY.txt').read_text())
