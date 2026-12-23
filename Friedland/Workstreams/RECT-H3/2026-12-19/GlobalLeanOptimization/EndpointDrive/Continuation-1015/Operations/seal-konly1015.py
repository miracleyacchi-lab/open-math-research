from pathlib import Path as P
import json,hashlib,tarfile,io
r=P.cwd();o=r/'h3-publish-1015';a=r/'h3-xinput-1015'
sha=lambda b:hashlib.sha256(b).hexdigest()
mods=[];fs={}
for stage,m in [('FamilyExactSelection','X2CommonMixedFullShift1015'),('OutExactSelection','X2MixedShiftOutOfFamily1015')]:
 d=a/stage; row={}
 for k,ext in [('source','lean'),('object','olean'),('strict','strict.log'),('kernel','kernel.log'),('accepted','accepted'),('audit','audit-decls'),('guard','guard.tsv')]:
  f=d/f'{m}.{ext}';row[k]=f.name;fs[f.name]=f.read_bytes()
 assert all(sha(fs[n])==h for h,n in (l.split() for l in fs[row['accepted']].decode().splitlines()))
 row['mode']='strict/audit unchanged; exact reachable provider K-only; not dispatcher paired result'
 for f in d.iterdir():
  if f.is_file() and f.name not in fs and f.suffix!='.olean':
   fs[stage+'/'+f.name]=f.read_bytes()
 mods.append(row)
 (o/'Verified/Central').mkdir(parents=True,exist_ok=True);(o/'Verified/Central'/row['source']).write_bytes(fs[row['source']])
fs['BATCH.json']=json.dumps(dict(toolchain='Lean 4.33.1',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',modules=mods,sha256={n:sha(b) for n,b in fs.items()}),indent=2).encode()
a=o/'Seals/konly-01.tar.gz'
with tarfile.open(a,'w:gz',compresslevel=5) as z:
 for n,b in sorted(fs.items()):
  i=tarfile.TarInfo(n);i.size=len(b);i.mtime=0;z.addfile(i,io.BytesIO(b))
print(a.stat().st_size,sha(a.read_bytes()))
b=a.read_bytes();paths=[];idx=o/'Seals/konly-01.parts.sha256'
for i in range(0,len(b),92000):
 f=P(str(a)+f'.part-{i//92000:02d}');f.write_bytes(b[i:i+92000]);paths.append(f'{sha(f.read_bytes())}  {f.relative_to(o)}')
idx.write_text('\n'.join(paths)+'\n')
(o/'Operations/batch-konly.paths').write_text('\n'.join([x.split('  ')[1] for x in paths]+[str(idx.relative_to(o))]+['Verified/Central/'+x['source'] for x in mods])+'\n')
