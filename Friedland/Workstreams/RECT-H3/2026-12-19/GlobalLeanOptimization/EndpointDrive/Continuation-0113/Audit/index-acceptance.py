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
 m=re.search(r'(?:real|wall_seconds|elapsed_s)[ =:\t]+(\d+(?:\.\d+)?)',s)
 n=re.search(r'(?:rss_kib|Maximum resident set size[^:]*:)[ =:\t]+(\d+)',s)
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
  ds=[c.parent,d]
  def file(places):
   for f in ds:
    try: return choose(f,n,places)
    except FileNotFoundError: pass
   rest=sorted(d.rglob(n+places[0].split('{m}')[-1]))
   if len(rest)==1:return rest[0]
   raise FileNotFoundError(str(places))
  src=file(['{m}.lean','Source/{m}.lean'])
  obj=file(['{m}.olean','obj/{m}.olean'])
  s=file(['log/{m}.strict','{m}.strict.log','{m}.R1.strict.log','{m}.strict'])
  k=file(['log/{m}.kernel','{m}.kernel.log','{m}.R1.kernel.log','{m}.kernel'])
  rows.append((n,c,src,obj,s,k))
 except FileNotFoundError as err:
  missing.append((str(c.relative_to(root)),str(err)))
(root/'Audit'/'ARCHIVED-ACCEPTANCE.tsv').write_text(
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
