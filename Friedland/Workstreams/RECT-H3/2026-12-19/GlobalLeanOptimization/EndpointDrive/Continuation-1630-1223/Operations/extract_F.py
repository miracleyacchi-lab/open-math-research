from pathlib import Path
import csv,hashlib,tarfile,io,shutil
R=Path('h3-recovery-1630'); O=R/'objects';O.mkdir(exist_ok=True);items={}
for path in (R/'F-archive-paths.txt').read_text().splitlines():
 if not path.endswith('.parts.sha256'): continue
 pp=R/'research-tree'/path; d=pp.parent; nm=pp.name.removesuffix('.parts.sha256'); st=path.split('/Continuation-')[1].split('-')[0]; raw=bytearray()
 for ln in pp.read_text().splitlines():
  h,rel=ln.split(maxsplit=1);part=d/Path(rel).name; b=part.read_bytes();assert hashlib.sha256(b).hexdigest()==h,(part,'sha');raw+=b
 out=R/'F-archives'/st/nm;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw)
 accept={a['module']:a for a in csv.DictReader((R/f'ACCEPTANCE-{st}.tsv').open(),delimiter='\t')}
 with tarfile.open(fileobj=io.BytesIO(raw),mode='r:gz') as t:
  for f in t.getmembers():
   if not f.isfile(): continue
   n=Path(f.name).name
   if '.' not in n:continue
   mo=n.split('.')[0];a=accept.get(mo)
   if not a:continue
   b=t.extractfile(f).read();s=hashlib.sha256(b).hexdigest()
   if n.endswith('.lean'): assert s==a['source_sha256'],(n,s,a['source_sha256'])
   if n.endswith('.olean'): assert s==a['object_sha256'],(n,s,a['object_sha256'])
   p=O/n
   if p.exists() and hashlib.sha256(p.read_bytes()).hexdigest()!=s:print('CONFLICT',n);continue
   p.write_bytes(b)
   if n.endswith('.olean'):items[mo]=(s,str(out))
# prior F exact source/object receipt
accept={a['module']:a for a in csv.DictReader((R/'ACCEPTANCE-1550.tsv').open(),delimiter='\t')}
for f in Path('h3-root-1630/FRecovered').iterdir():
 n=f.name; a=accept.get(f.stem)
 if f.suffix in ['.lean','.olean']:
  assert a and hashlib.sha256(f.read_bytes()).hexdigest()==a['source_sha256' if f.suffix=='.lean' else 'object_sha256']
 if (O/n).exists() and (O/n).read_bytes()!=f.read_bytes(): print('CONFLICT',n);continue
 shutil.copyfile(f,O/n)
 if f.suffix=='.olean': items[f.stem]=(a['object_sha256'],'FRecovered prior seals')
print('recovered',len(items));print('\n'.join(k+' '+v[0] for k,v in items.items()))
