from pathlib import Path
import re,csv,hashlib,sys
R=Path('h3-recovery-1630');O=R/'objects'; dirs=[O,R/'prior-E-seals/sources',R/'legacy-common',R/'legacy']+[x for x in Path('h3-root-1630').iterdir() if x.is_dir()]; expected={}
for f in R.glob('ACCEPTANCE-*.tsv'):
 for a in csv.DictReader(f.open(),delimiter='\t'):expected.setdefault(a['module'],set()).add(a['object_sha256'])
for a in csv.DictReader((R/'P50/contents/h3-root-1140/FiveM18Fresh/ACTUAL-FINAL-CLOSURE.tsv').open(),delimiter='\t'):expected.setdefault(a['module'],set()).add(a['sha256'])
for p in Path('h3-root-1630').glob('*/*.accepted'):
 for line in p.read_text().splitlines():
  h,n=line.split(maxsplit=1)
  if n.endswith('.olean'):expected.setdefault(Path(n).stem,set()).add(h)
for m0 in sys.argv[1:]:
 todo=[m0];seen=set();miss=set();rows=[]
 while todo:
  m=todo.pop()
  if m in seen or m.startswith(('Mathlib','Lean','Init','Std','Batteries','Aesop')):continue
  seen.add(m);s=next((d/(m+'.lean') for d in dirs if (d/(m+'.lean')).is_file()),None);o=next((d/(m+'.olean') for d in dirs if (d/(m+'.olean')).is_file()),None)
  if not s or not o:miss.add(m);continue
  h=hashlib.sha256(o.read_bytes()).hexdigest();rows.append((m,h,'EXACT' if h in expected.get(m,set()) else 'UNPINNED',str(o),str(s)));todo.extend(re.findall(r'^import\s+(\S+)',s.read_text(),re.M))
 print(m0,'closure research',len(seen),'missing',miss,'unmatched',[x[0] for x in rows if x[2]!='EXACT']);(R/f'F-{m0}-inputs.tsv').write_text('\n'.join('\t'.join(x) for x in rows)+'\n')
