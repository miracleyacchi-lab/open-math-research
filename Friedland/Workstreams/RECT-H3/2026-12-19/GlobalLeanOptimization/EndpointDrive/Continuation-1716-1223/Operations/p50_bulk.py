#!/usr/bin/env python3
"""Read-only fixed Git blob recovery of exact P50 researcher objects.
Resumes from verified object/member records. Uses isolated bare store. Stops
between batches when STOP exists. No Lean execution, no repository push."""
from pathlib import Path
import csv,gzip,hashlib,collections,subprocess,tarfile,io,re,time,sys,json
R=Path('h3-migration-1716');P=Path('h3-publish-1716-1223/Recovery');D=R/'P50-Bulk'; D.mkdir(exist_ok=True); O=D/'objects';O.mkdir(exist_ok=True); G=['git','--git-dir='+str(D/'store.git')]
repo='https://github.com/miracleyacchi-lab/open-math-research.git'; base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'; ref='d1e45efc5e4aff5beaab23bdcc9b913345866571'
def sha(b):return hashlib.sha256(b).hexdigest()
tree={}
for l in (R/'REMOTE-OLD-BLOB-TREE.tsv').read_text().splitlines():
 x,p=l.split('\t',1)
 if p.startswith(base):tree[p]=x.split()[2]
h={}
for f in (R/'Metadata').rglob('CHECKPOINTS.tsv'):
 for x in csv.DictReader(f.open(errors='replace'),delimiter='\t'):
  a=x.get('archive');v=x.get('archive_sha256')
  if a and v:h[base+str(f.parent.relative_to(R/'Metadata'))+'/'+a]=v
rows=list(csv.DictReader(gzip.open(P/'P50-RESEARCH-LEDGER.tsv.gz','rt'),delimiter='\t'))
pins={x['module']:x['expected_sha256'] for x in rows}
by={x['module']:x for x in rows}
# Breadth-first through actual binary import graph, then remaining.
order=[];q=collections.deque(['FiveM18CutP491140']); seen=set()
while q:
 n=q.popleft()
 if n in seen or n not in by:continue
 seen.add(n);order.append(n);q.extend(by[n]['immediate_imports'].split(','))
order+=sorted(set(by)-seen)
jobs=collections.OrderedDict()
for n in order:
 x=by[n]
 if x['status']!='RECEIPT_PINNED_ARCHIVE_UNREAD':continue
 rec=x['receipt_pinned_candidate'].split(' | ')[0].split('::'); arc=rec[1]
 if arc not in h:continue
 jobs.setdefault(arc,set()).add(n)
if not (D/'store.git').is_dir():subprocess.run(['git','init','--bare',str(D/'store.git')],check=True,stdout=subprocess.DEVNULL)
def blob(p):return subprocess.check_output(G+['cat-file','blob',tree[p]])
def has(oid):return subprocess.run(G+['cat-file','-e',oid],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
# Direct part names are fixed tree data; exact part SHA also checked from manifest.
def parts(a):
 if a in tree:return [a],None
 l=sorted(p for p in tree if p.startswith(a+'.part') and not p.endswith('.sha256'))
 m=next((m for m in (a+'.parts.sha256',a.removesuffix('.tar.gz')+'.parts.sha256') if m in tree),None)
 return l,m
done=set()
receipt=D/'VERIFIED-PARTS.tsv'; members=D/'VERIFIED-MEMBERS.tsv'; life=D/'ARCHIVES.tsv'
for f,hdr in [(receipt,'commit\tarchive\tpart\tsha256\tgit_blob\tevidence\n'),(members,'module\tsha256\tcommit\tarchive\tmember\tstatus\n'),(life,'commit\tarchive\tsha256\tbytes\tmatched_objects\tstatus\n')]:
 if not f.exists():f.write_text(hdr)
 else:
  if f==life:done={x['archive'] for x in csv.DictReader(f.open(),delimiter='\t') if x['status']=='exact'}
todo=[(a,ns,*parts(a)) for a,ns in jobs.items() if a not in done]
print('jobs',len(todo),'done',len(done),flush=True)
with receipt.open('a') as pr,members.open('a') as mr,life.open('a') as ar:
 for start in range(0,len(todo),35):
  if (D/'STOP').exists():break
  chunk=todo[start:start+35]; ids={tree[p] for a,ns,ps,m in chunk for p in ps+([m] if m else [])}
  need=[x for x in sorted(ids) if not has(x)]
  t=time.monotonic()
  if need:
   try:subprocess.run(G+['fetch','--no-tags','--no-write-fetch-head',repo]+need,check=True,timeout=180,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
   except Exception as e:print('fetch fail',start,e,flush=True);break
  print('fetch batch',start,len(need),round(time.monotonic()-t,2),flush=True)
  for a,ns,ps,m in chunk:
   try:
    expected={}
    if m:
     for ln in blob(m).decode().splitlines():
      hh,n=ln.split(maxsplit=1);expected[Path(n).name]=hh
     if ps and set(expected)!={Path(p).name for p in ps}:raise ValueError('part manifest mismatch')
    data=[]
    for p in ps:
     b=blob(p);hh=sha(b)
     if m and expected[Path(p).name]!=hh:raise ValueError('part sha mismatch '+p)
     data.append(b); pr.write(f'{ref}\t{a}\t{p}\t{hh}\t{tree[p]}\t'+('part-manifest exact' if m else 'fixed blob & aggregate check')+'\n')
    z=b''.join(data);zh=sha(z)
    if zh!=h[a]:raise ValueError('archive sha mismatch')
    matched=0
    with tarfile.open(fileobj=io.BytesIO(z)) as tf:
     for mem in tf:
      if not mem.isfile() or not mem.name.endswith('.olean'):continue
      n=Path(mem.name).stem
      if n not in pins:continue
      b=tf.extractfile(mem).read(); hv=sha(b)
      if hv!=pins[n]:continue
      out=O/(n+'.olean')
      if out.exists() and sha(out.read_bytes())!=hv:raise ValueError('existing mismatch '+n)
      if not out.exists():out.write_bytes(b)
      mr.write(f'{n}\t{hv}\t{ref}\t{a}\t{mem.name}\texact\n');matched+=1
    ar.write(f'{ref}\t{a}\t{zh}\t{len(z)}\t{matched}\texact\n');pr.flush();mr.flush();ar.flush()
   except Exception as e:print('archive error',a,e,flush=True);ar.write(f'{ref}\t{a}\t\t0\t0\terror:{e}\n'); ar.flush()
  print('complete',min(start+35,len(todo)), 'objects',len(list(O.glob('*.olean'))),flush=True)
