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
for c in sorted(root.glob('*/**/*.accepted')):
 d=root/c.relative_to(root).parts[0]; n=c.stem
 src=choose(d,n,['{m}.lean','Source/{m}.lean'])
 obj=choose(d,n,['{m}.olean','obj/{m}.olean'])
 s=choose(d,n,['log/{m}.strict','{m}.strict.log']); k=choose(d,n,['log/{m}.kernel','{m}.kernel.log'])
 rows.append((n,c,src,obj,s,k))
for src in sorted((root/'General/Verified').glob('*.lean')):
 n=src.stem; d=src.parent
 rows.append((n,d/'SHA256SUMS',src,d/f'{n}.olean',d/f'{n}.R1.strict.log',d/f'{n}.R1.kernel.log'))
with (root/'ACCEPTANCE.tsv').open('w') as f:
 out=csv.writer(f,delimiter='\t',lineterminator='\n')
 out.writerow('module receipt source object strict kernel sourceSHA256 objectSHA256 strictSHA256 kernelSHA256 strict_s strict_peak_KiB kernel_s kernel_peak_KiB'.split())
 for n,c,src,obj,s,k in rows:
  out.writerow([n,*[str(p.relative_to(root)) for p in (c,src,obj,s,k)],*[digest(p) for p in (src,obj,s,k)],*metrics(s),*metrics(k)])
