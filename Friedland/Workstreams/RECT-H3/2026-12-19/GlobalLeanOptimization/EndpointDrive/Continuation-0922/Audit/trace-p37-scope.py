from pathlib import Path
import re, csv, collections, sys, hashlib
cwd=Path.cwd()
roots=[*sorted(cwd.glob('h3-publish-*')),cwd/'h3-p37-exact-recovery',cwd/'h3-d2-recovery-0330',cwd/'h3-p38-recovery-0412']
pat=re.compile(r'^\s*(?:abbrev|def)\s+(\w+)\s*(?::[^=]*?)?\s*:=\s*afterHit\s+(\w+)\s+(\w+)',re.M)
row=collections.defaultdict(dict)
selected={r['module']:r['olean_sha256'] for r in csv.DictReader(open('h3-publish-0857/OfficialReplay/FinalUnion/P37-SELECTED.tsv'),delimiter='\t') if r['kind']=='research'}
for d in roots:
 for p in d.rglob('*.lean'):
  if any(t in p.parts for t in ('.git',)): continue
  if p.stem not in selected: continue
  s=p.read_text(errors='replace')
  for k,parent,hit in pat.findall(s):
   if parent=='full' or parent.startswith('scope') or parent.startswith('P'):
    row[k].setdefault((parent,hit),[]).append(str(p.relative_to(cwd)))
w=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
w.writerow(['scope','parent','hit','selected_source_module','selected_olean_sha256','resolution'])
name='scopeAfterG29D2425660203'
seen=set()
while name not in seen:
 seen.add(name)
 xs=row.get(name,{})
 if len(xs)!=1:
  w.writerow([name,'','','','',('outside simple afterHit pattern' if not xs else f'ambiguous: {list(xs)}')])
  break
 (p,h),paths=next(iter(xs.items()))
 m=Path(sorted(paths,key=lambda x:(len(x),x))[0]).stem
 w.writerow([name,p,h,m,selected[m],f'{len(paths)} candidate source occurrences; no new Lean verification'])
 name=p
