#!/usr/bin/env python3
from pathlib import Path
import hashlib,re,json,csv
root=Path(__file__).resolve().parent.parent
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def metrics(p):
 s=p.read_text(errors='replace')
 for line in reversed(s.splitlines()):
  if line.lstrip().startswith('{'):
   try:
    t=json.loads(line); k=t.get('exit',t.get('exit_code'))
    if k is not None:
     if int(k)!=0: raise ValueError("nonzero exit "+str(p))
     return t.get('wallSeconds',t.get('elapsed_s','')),t.get('peakChildKiB',t.get('rss_kib',''))
   except json.JSONDecodeError: pass
 m=re.search(r'(?:real|wall|wall_seconds|elapsed_s)[ =:\t]+(\d+(?:\.\d+)?)',s)
 if re.search(r'\bexit=[1-9]\d*',s): raise ValueError('nonzero exit '+str(p))
 n=re.search(r'(?:peakKiB|rss_kib|Maximum resident set size[^:]*:)[ =:\t]+(\d+)',s)
 return (m[1] if m else '',n[1] if n else '')
def choose(d,n,places):
 cand=[d/p.replace('{m}',n) for p in places]
 for p in cand:
  if p.is_file():return p
 for p in cand:
  fallbacks=sorted(p.parent.glob(n+'.*'+p.name.removeprefix(n)),reverse=True)
  if fallbacks:return fallbacks[0]
 raise FileNotFoundError(str(cand))
rows=[]
missing=[]
for c in sorted(root.glob('*/**/*.accepted')):
 d=root/c.relative_to(root).parts[0]; n=c.stem
 try:
  def valid_artifacts(receipt):
   vals=[]
   for raw in receipt.read_text().splitlines()[:4]:
    h,fn=raw.split(maxsplit=1)
    fn=fn.strip(); p=Path(fn)
    opts=[d/p,c.parent/p]
    if p.is_absolute():
     opts.append(d/Path(*p.parts[p.parts.index(d.name)+1:]) if d.name in p.parts else d/p.name)
    opts.extend(d.rglob(p.name))
    match=next((f for f in opts if f.is_relative_to(d) and f.is_file() and digest(f)==h),None)
    if match is None: return None
    vals.append(match)
   return vals if len(vals)==4 else None
  if d.name=='G29':
   pin=c.read_text().split()[0]
   candidates=[r for r in c.parent.glob(n+'*.SHA256')
    if r.read_text().split()[0]==pin]
   found=next((v for r in candidates if (v:=valid_artifacts(r))),None)
  else:
   found=valid_artifacts(c)
  if not found: raise FileNotFoundError('exact receipt not found for '+str(c))
  src,obj,s,k=found
  rows.append((n,c,src,obj,s,k))
 except FileNotFoundError as err:
  missing.append((str(c.relative_to(root)),str(err)))
(root/'Geometry'/'ARCHIVED-ACCEPTANCE.tsv').write_text(
 'receipt\tobject_location\n'+''.join(x+'\tSee lane archive and manifest: '+y+'\n' for x,y in missing))
def ref(p):
 if p.is_relative_to(root): return str(p.relative_to(root))
 pin=root.parent/'h3-publish-2320'
 if p.is_relative_to(pin): return '56748553760e7f19c5723eb2a4e84bb279fb7610:Continuation-2320/'+str(p.relative_to(pin))
 raise ValueError(str(p))
with (root/'ACCEPTANCE.tsv').open('w') as f:
 out=csv.writer(f,delimiter='\t',lineterminator='\n')
 out.writerow('module receipt source object strict kernel sourceSHA256 objectSHA256 strictSHA256 kernelSHA256 strict_s strict_peak_KiB kernel_s kernel_peak_KiB'.split())
 for n,c,src,obj,s,k in rows:
  out.writerow([n,*[ref(p) for p in (c,src,obj,s,k)],*[digest(p) for p in (src,obj,s,k)],*metrics(s),*metrics(k)])
