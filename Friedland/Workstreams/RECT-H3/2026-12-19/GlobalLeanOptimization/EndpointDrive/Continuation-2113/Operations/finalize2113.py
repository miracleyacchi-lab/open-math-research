from pathlib import Path
import hashlib,json,subprocess,sys,shutil,re
R=Path.cwd();P=R/'h3-publish-2113';Q=R/'h3-dispatch-2113';O=P/'Operations'
assert (Q/'STOP').exists()
e=[json.loads(x)for x in (Q/'events.jsonl').read_text().splitlines()]
assert not {x['id'] for x in e if x['status']=='dispatched'}-{x['id']for x in e if x['status']!='dispatched'}
with (O/'batch-final.paths').open('w') as f:subprocess.run([sys.executable,str(O/'seal-new.py'),'--flush'],check=True,stdout=f)
subprocess.run([sys.executable,str(O/'collect-types.py')],check=True)
subprocess.run([sys.executable,str(O/'final-archive.py')],check=True)
def parts(p):
 b=p.read_bytes()
 if len(b)<=92000:return [p.relative_to(P).as_posix()]
 rows=[];out=[]
 for i in range(0,len(b),92000):
  f=p.with_name(p.name+f'.part-{i//92000:02}');f.write_bytes(b[i:i+92000]);r=f.relative_to(P).as_posix();out.append(r);rows.append(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {r}')
 f=p.with_name(p.name+'.parts.sha256');f.write_text('\n'.join(rows)+'\n');out.append(f.relative_to(P).as_posix())
 return out
paths=[]
for f in [O/'batch-final.paths',O/'final-meta.paths']:paths+=f.read_text().splitlines()
for f in [P/'Audit/DECLARATION-TYPES.txt',P/'Audit/SHORT-SHIFT-REDUNDANCY.ja.md',P/'Audit/BELOW-Q-SYMBOLIC.ja.md',P/'Audit/CENTRAL-2113.ja.md',P/'OfficialReplay/NEW-OFFICIAL-ROOT.lean',O/'finalize2113.py',O/'collect-types.py',O/'batch-final.paths',O/'final-meta.paths']:
 paths+=parts(f)
paths=sorted(set(paths))
allpaths=set(paths)
for f in sorted(O.glob('batch-*.paths')):allpaths.update(f.read_text().splitlines())
for f in sorted((P/'OfficialReplay').glob('p*-root-archive.paths')):allpaths.update(f.read_text().splitlines())
assert allpaths
for f in allpaths:assert (P/f).is_file(),f
manifest=P/'FINAL-SAVED-SHA256SUMS'
manifest.write_text(''.join(f'{hashlib.sha256((P/f).read_bytes()).hexdigest()}  {f}\n' for f in sorted(allpaths)))
paths+=parts(manifest)
(O/'final-publish.paths').write_text('\n'.join(sorted(set(paths)))+'\n')
print('FINAL PATHS',len(set(paths)),'FULL MANIFEST',len(allpaths))
