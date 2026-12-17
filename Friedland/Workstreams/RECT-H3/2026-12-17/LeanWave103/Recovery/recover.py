import sys,pathlib,subprocess,re,json,os
d='/tmp/h3-wave101/repo'
def git(*args): return subprocess.check_output(['git','-C',d,*args])
p={}
for f in git('ls-tree','-r','--name-only','HEAD').decode().splitlines():
 if f.endswith('.lean'):
  p.setdefault(pathlib.Path(f).stem,[]).append(f)
seen={}; missing=set(); order=[]; external=set()
def priority(f):
 if '/paper/Lean/' in f:return (-1,f)
 if 'LeanArchive/' in f:return (9,f)
 if '/LeanWave' in f:return (0,f)
 return (3,f)
def visit(n):
 if n.startswith(('Lean','Mathlib','Init','Std')): external.add(n);return
 if n in seen or n in missing:return
 seen[n]={}
 if n not in p:missing.add(n);return
 paths=sorted(p[n], key=priority)
 path=paths[0]; b=git('show','HEAD:'+path)
 with open('src/'+n+'.lean','wb') as f:f.write(b)
 h=git('rev-parse','HEAD:'+path).decode().strip()
 seen[n]={'path':path,'hash':h,'alternatives':paths[1:]}
 for k in re.findall(r'^import\s+([A-Za-z0-9_.\'-]+)',b.decode(),re.M):visit(k)
 order.append(n)
os.makedirs('src',exist_ok=True);os.makedirs('logs',exist_ok=True)
visit('EarlyCanonicalPurePhysical101')
pathlib.Path('ORDER').write_text('\n'.join(order)+'\n')
pathlib.Path('EXTERNAL').write_text('\n'.join(sorted(external))+'\n')
pathlib.Path('PROVENANCE.json').write_text(json.dumps(seen,indent=2))
print(len(order),'modules; missing',missing)
print('ambiguous:',[n for n,x in seen.items() if x.get('alternatives')])
