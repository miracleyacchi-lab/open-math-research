import json,re,pathlib,subprocess
base=pathlib.Path('foundation-sources')
root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/1a117c2175bf24c9810007e0c5c6b8d45762aa87/'
tree=json.load(open('tree-0203.json'))['tree']
orig='Friedland/Workstreams/RECT-H3/2026-12-16/paper/'
pool=[x for x in tree if x['path'].startswith((orig+'Lean/',orig+'LeanLowMemory/')) and x['path'].endswith('.lean')]
todo=['SmallModGrid'];seen=set(); pins=[]
for m in todo:
 if m in seen:continue
 seen.add(m)
 hits=[x for x in pool if x['path'].endswith('/'+m+'.lean')]
 if not hits:
  print('external/missing',m);continue
 assert len(set(x['sha'] for x in hits))==1,(m,hits)
 f=base/(m+'.lean')
 if not f.exists():
  subprocess.run(['curl','-fLsS','--retry','2','--max-time','24',root+hits[0]['path'],'-o',str(f)],check=True)
 actual=subprocess.check_output(['git','hash-object',str(f)],text=True).strip()
 assert actual==hits[0]['sha'],(m,actual,hits[0]['sha'])
 pins.append((m,actual,hits[0]['path']))
 children=[]
 for n in re.findall(r'^import (\S+)',f.read_text(),re.M):
  if n.startswith(('Mathlib.','Init.','Lean.','Std.')):continue
  children.append(n)
 todo.extend(children)
 print(m,actual,children,flush=True)
(base/'SOURCE-GIT-PINS.tsv').write_text('\n'.join('\t'.join(p) for p in sorted(pins))+'\n')
