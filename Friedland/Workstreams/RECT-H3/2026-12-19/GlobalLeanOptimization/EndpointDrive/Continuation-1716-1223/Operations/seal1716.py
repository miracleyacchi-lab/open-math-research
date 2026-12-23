from pathlib import Path
import hashlib, tarfile, io, json, shutil,sys,collections
P=Path('h3-publish-1716-1223'); S=Path('.'); out=P/'Seals';out.mkdir(exist_ok=True);index=P/'Operations/SEALED-INDEX.tsv'; old=set(x.split('\t')[0] for x in index.read_text().splitlines()) if index.exists() else set(); group=[]
roots={'A':'h3-xinput-1716','B':'h3-xalloc-1716','C':'h3-small-1716','D':'h3-early-1716-1223','E':'h3-four-1716','F':'h3-root-1716'}
for lane,stage in roots.items():
 p=Path(stage)
 if not p.exists():continue
 if lane=='C': candidates=p.glob('Stage/*.accepted')
 elif lane=='D': candidates=p.glob('Check/*.accepted')
 elif lane=='F': candidates=(p/'Divisor86').rglob('*.accepted')
 else: candidates=p.glob('*/*.accepted')
 for f in sorted(candidates):
  if f.parent.name in ('FRecovered','Recovery','Resume','LegacyRebuilt','Rebuilt','Drafts','Seals','Report','EarlyBalancedOwners100','ExactExtra'):continue
  if str(f) in old:continue
  mo=f.stem; files=[]
  for line in f.read_text().splitlines():
   try:h,x=line.split(maxsplit=1)
   except:raise ValueError(f)
   q=f.parent/Path(x).name
   if not q.exists() or hashlib.sha256(q.read_bytes()).hexdigest()!=h:raise ValueError((f,q,'sha wrong'))
   files.append(q)
  if len(files)!=4:raise ValueError((f,len(files)))
  if not all((f.parent/(mo+x)).exists() for x in ['.audit-decls','.guard.tsv']):raise ValueError((f,'audit receipts missing'))
  files += [f,f.parent/(mo+'.audit-decls'),f.parent/(mo+'.guard.tsv')]
  group.append((lane,mo,f,files))
if not group:sys.exit(0)
append=[]; paths=[]
for i in range(0,len(group),3):
 batch=group[i:i+3]; n=1+len(list(out.glob('batch-*.parts.sha256'))); name=f'batch-{n:03d}'; buf=io.BytesIO()
 with tarfile.open(fileobj=buf,mode='w:gz') as t:
  for lane,m,f,files in batch:
   for q in files:t.add(q,arcname=str(q))
   src=next(q for q in files if q.suffix=='.lean'); dst=P/'Verified'/lane/(m+'.lean');dst.parent.mkdir(exist_ok=True)
   if src.stat().st_size<=230000:shutil.copyfile(src,dst);paths.append(str(dst.relative_to(P)))
   else:
    hparts=[];data=src.read_bytes()
    for j in range(0,len(data),230000):
     z=dst.with_name(dst.name+f'.part-{j//230000:03d}');z.write_bytes(data[j:j+230000]);r=str(z.relative_to(P));paths.append(r);hparts.append(hashlib.sha256(z.read_bytes()).hexdigest()+'  '+r)
    z=dst.with_name(dst.name+'.parts.sha256');z.write_text('\n'.join(hparts)+'\n');paths.append(str(z.relative_to(P)))
   append.append(str(f)+'\t'+lane+'\t'+m+'\t'+name+'\t'+hashlib.sha256(src.read_bytes()).hexdigest()+'\t'+hashlib.sha256((f.parent/(m+'.olean')).read_bytes()).hexdigest())
 raw=buf.getvalue(); hashes=[]
 for j in range(0,len(raw),230000):
  f=out/(name+f'.tar.gz.part-{j//230000:03d}');f.write_bytes(raw[j:j+230000]);p=str(f.relative_to(P));paths.append(p);hashes.append(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+p)
 q=out/(name+'.parts.sha256');q.write_text('\n'.join(hashes)+'\n');paths.append(str(q.relative_to(P)))
with index.open('a') as f:f.write('\n'.join(append)+'\n')
print('\n'.join(paths))
