from pathlib import Path
import collections,csv,hashlib,json,re
r=Path.cwd()
d=r/'h3-publish-1237/OfficialReplay'
selected={x['module']:x for x in csv.DictReader((d/'FinalUnion/P38-SELECTED.tsv').open(),delimiter='\t')}
frontier=[x['module'] for x in csv.DictReader((d/'FinalUnion/P38-FRONTIER.tsv').open(),delimiter='\t')]
sroots=[r/'h3-lane1-0857/sources',r/'h3-lane1-0857/baseline',r/'h3-publish-0453/OfficialReplay/orig',r/'h3-publish-0453/ThirdClosure',r/'h3-recover-official-0330',r/'h3-early-1207',r/'h3-p37-exact-recovery']+sorted(r.glob('h3-publish-*/'))
db=collections.defaultdict(list)
for q in sroots:
 for p in q.rglob('*.lean'):
  if p not in db[p.stem]:db[p.stem].append(p)
read=lambda f: list(csv.DictReader(f.open(),delimiter='\t'))
aa={}; dig=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for pub in ('1207','1237','1140','1057'):
 for row in read(r/f'h3-publish-{pub}/METRICS.tsv'):
  aa.setdefault(row['module'],row.get('source_sha256'))
hist=r/'h3-spine-1207/SOURCE-INPUTS.tsv'
b={l.split('\t')[0]:Path(l.split('\t')[3]) for l in hist.read_text().splitlines() if len(l.split('\t'))>=4}
M={}
def scan(m):
 if m in M or m in selected or m.startswith(('Mathlib.','Init.','Lean.')) or m=='Init':return
 ps=[p for p in db.get(m,[]) if p.is_file()]
 if not ps:M[m]=(None,[]);return
 p=next((p for p in ps if aa.get(m)==dig(p)),None) or (b[m] if b.get(m) and b[m].is_file() else ps[0])
 deps=re.findall(r'^(?:public )?import\s+([^\n]+)',p.read_text(errors='replace'),re.M)
 ds=[x.split()[0] for x in deps]
 M[m]=(p,ds)
 for n in ds:scan(n)
for m in frontier:scan(m)
print('module\tstate\tsource_path\timports_not_selected')
for n,(p,ds) in sorted(M.items()): 
 rem=[x for x in ds if x in M]
 print(n,'source absent' if not p else 'statically ready' if not rem else 'remaining source prerequisites',str(p.relative_to(r)) if p else '',','.join(rem),sep='\t')
