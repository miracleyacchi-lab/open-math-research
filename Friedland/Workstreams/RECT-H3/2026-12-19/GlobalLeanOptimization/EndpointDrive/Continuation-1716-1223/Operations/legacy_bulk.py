from pathlib import Path
import csv,gzip,collections,subprocess,hashlib,io,tarfile,re,time
R=Path('h3-migration-1716');P=Path('h3-publish-1716-1223/Recovery');D=R/'P50-LegacyBulk';D.mkdir(exist_ok=True);O=D/'objects';O.mkdir(exist_ok=True)
G=['git','--git-dir='+str(R/'P50-Bulk/store.git')];ref='d1e45efc5e4aff5beaab23bdcc9b913345866571';base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/';repo='https://github.com/miracleyacchi-lab/open-math-research.git'
sha=lambda b:hashlib.sha256(b).hexdigest()
tree={}
for l in (R/'REMOTE-OLD-BLOB-TREE.tsv').read_text().splitlines():
 x,p=l.split('\t',1)
 if p.startswith(base):tree[p]=x.split()[2]
allarc=collections.defaultdict(list)
for p in tree:
 m=re.match(r'(.+\.tar\.gz)\.part-?\d+$',p)
 if m:allarc[m.group(1)].append(p)
 elif p.endswith('.tar.gz'):allarc[p].append(p)
bycont=collections.defaultdict(list)
for p in allarc:bycont[p.split('/EndpointDrive/')[1].split('/')[0]].append(p)
h={}
for f in (R/'Metadata').rglob('CHECKPOINTS.tsv'):
 for x in csv.DictReader(f.open(errors='replace'),delimiter='\t'):
  a=x.get('archive');v=x.get('archive_sha256')
  if a and v:h[base+str(f.parent.relative_to(R/'Metadata'))+'/'+a]=v
rows=list(csv.DictReader(gzip.open(P/'P50-RESEARCH-LEDGER.tsv.gz','rt'),delimiter='\t'))
pins={x['module']:x['expected_sha256'] for x in rows};need={x['module'] for x in rows if x['status'] in ('UNLOCATED','DIRECT_CANDIDATE_UNREAD')}
jobs=collections.defaultdict(set);reason={}
for f in (R/'Metadata').rglob('*.tsv'):
 rel=str(f.relative_to(R/'Metadata'));cont=rel.split('/')[0]
 for x in csv.DictReader(f.open(errors='replace'),delimiter='\t'):
  n=x.get('module','');expected=x.get('object_sha256') or x.get('olean_sha256') or x.get('objectSHA256') or x.get('olean_SHA256') or x.get('accepted_olean_sha256') or x.get('verified_olean_sha256')
  if n not in need or expected!=pins[n]:continue
  a=x.get('archive',''); area=(x.get('object') or x.get('receipt') or x.get('source_path') or '').split('/')[0]
  if a:
   a=base+cont+'/'+a
   if a in allarc:jobs[a].add(n);reason[a]='explicit historical receipt'
  elif area and area not in ('','h3','Source','Verified','/workspace'):
   # Old ACCEPTANCE lists area/obj, archives are grouped by area.
   for a in bycont[cont]:
    if re.search(r'(?:/|-)'+re.escape(area)+r'(?:[-_/]|\.tar\.gz)',a,re.I):
     if len(allarc[a])<=50:jobs[a].add(n);reason.setdefault(a,'historical receipt area match (member SHA required)')
# restrict to targeted archived areas. prioritize high expected coverage; explicit still favored
jobs=sorted(jobs.items(),key=lambda kv:(-len(kv[1])/max(1,len(allarc[kv[0]])),kv[0]))[:95]
print('candidate archives',len(jobs),'targets',len(set.union(*(v for _,v in jobs))),flush=True)
def blob(p):return subprocess.check_output(G+['cat-file','blob',tree[p]])
def has(oid):return subprocess.run(G+['cat-file','-e',oid],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
with (D/'VERIFIED-PARTS.tsv').open('w') as pr,(D/'VERIFIED-MEMBERS.tsv').open('w') as mr,(D/'ARCHIVES.tsv').open('w') as ar,(D/'ALL-ARCHIVE-MEMBERS.tsv').open('w') as allm:
 pr.write('commit\tarchive\tpart\tsha256\tgit_blob\tevidence\n');mr.write('module\tsha256\tcommit\tarchive\tmember\tstatus\n');ar.write('commit\tarchive\tsha256\tbytes\tmatched_objects\tstatus\n');allm.write('sha256\tcommit\tarchive\tmember\tbytes\n')
 for i in range(0,len(jobs),15):
  if (D/'STOP').exists():break
  batch=jobs[i:i+15];pall=set()
  for a,ns in batch:
   pall.update(allarc[a])
   for m in (a+'.parts.sha256',a.removesuffix('.tar.gz')+'.parts.sha256',a+'.sha256'):
    if m in tree:pall.add(m)
  ids=[tree[p] for p in pall if not has(tree[p])]
  t=time.monotonic()
  if ids:
   try:subprocess.run(G+['fetch','--no-tags','--no-write-fetch-head',repo]+sorted(set(ids)),check=True,timeout=120,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
   except Exception as e:print('fetch fail',i,e,flush=True);break
  print('fetch',i,len(ids),round(time.monotonic()-t,2),flush=True)
  for a,ns in batch:
   try:
    ps=sorted(allarc[a]);expected={};agg=h.get(a)
    m=next((m for m in (a+'.parts.sha256',a.removesuffix('.tar.gz')+'.parts.sha256') if m in tree),None)
    if m:
     for ln in blob(m).decode().splitlines():
      hh,n=ln.split(maxsplit=1);expected[Path(n).name]=hh
     if set(expected)!={Path(p).name for p in ps}:raise ValueError('part list mismatch')
    if a+'.sha256' in tree:
     s=blob(a+'.sha256').decode(errors='replace'); mo=re.search(r'[0-9a-f]{64}',s)
     if mo:
      if agg and agg!=mo[0]:raise ValueError('archive SHA source conflict')
      agg=mo[0]
    data=[]
    for p in ps:
     b=blob(p);hh=sha(b)
     if expected and expected[Path(p).name]!=hh:raise ValueError('part mismatch')
     data.append(b);pr.write(f'{ref}\t{a}\t{p}\t{hh}\t{tree[p]}\t'+('part-manifest exact' if expected else 'fixed Git blob')+'\n')
    z=b''.join(data);zh=sha(z)
    if agg and zh!=agg:raise ValueError('archive SHA mismatch')
    matched=0
    with tarfile.open(fileobj=io.BytesIO(z)) as tf:
     for mem in tf:
      if not mem.isfile():continue
      b=tf.extractfile(mem).read();hv=sha(b)
      # An original aggregate hash, or all expected part hashes, establishes entire archive custody.
      if agg or expected:allm.write(f'{hv}\t{ref}\t{a}\t{mem.name}\t{len(b)}\n')
      if not mem.name.endswith('.olean'):continue
      n=Path(mem.name).stem
      if n not in need or hv!=pins[n]:continue
      dest=O/(n+'.olean')
      if not dest.exists():dest.write_bytes(b)
      else:assert sha(dest.read_bytes())==hv
      mr.write(f'{n}\t{hv}\t{ref}\t{a}\t{mem.name}\texact\n');matched+=1
    ar.write(f'{ref}\t{a}\t{zh}\t{len(z)}\t{matched}\t'+('exact' if agg or expected else 'Git blob + exact target member; old aggregate absent')+'\n')
   except Exception as e:print('archive error',a,e,flush=True);ar.write(f'{ref}\t{a}\t\t0\t0\terror:{e}\n')
  pr.flush();mr.flush();ar.flush();allm.flush()
  print('complete',min(i+15,len(jobs)),'objects',len(list(O.glob('*.olean'))),flush=True)
