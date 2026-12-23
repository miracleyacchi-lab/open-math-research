from pathlib import Path
import csv,gzip,collections,hashlib,os,tarfile,io,re,sys,json
P=Path('h3-publish-1716-1223');R=Path('h3-migration-1716');OLD=Path('h3-publish-1630-1223')
base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
oldref='d1e45efc5e4aff5beaab23bdcc9b913345866571';ref='3a4d84c75f8e945eac5ae8aceb9b815e18592399'
sha=lambda b:hashlib.sha256(b).hexdigest()
idx=collections.defaultdict(list)
for a in csv.DictReader(gzip.open(P/'Recovery/VERIFIED-REMOTE-MEMBERS.tsv.gz','rt'),delimiter='\t'):idx[a['sha256']].append(a['fixed_commit']+'::'+a['remote_archive']+'::'+a['member'])
tree=collections.defaultdict(list)
for l in (R/'REMOTE-OLD-BLOB-TREE.tsv').read_text().splitlines():
 x,p=l.split('\t',1)
 if p.startswith('Friedland/Workstreams/RECT-H3/') and x.split()[1]=='blob':tree[x.split()[2]].append(p)
# A legacy raw archives: fixed Git part identities and locally matched full SHA.
A=Path('h3-xinput-1716'); am=[]
for x in csv.DictReader((A/'ARCHIVES-LOCAL-SHA256.tsv').open(),delimiter='\t'):
 f=A/'Archives'/x['archive_local_name']
 if not f.is_file():continue
 b=f.read_bytes()
 if sha(b)!=x['sha256']:raise ValueError(f)
 arc=base+x['archive_local_name'].replace('--','/')
 try:
  with tarfile.open(fileobj=io.BytesIO(b)) as t:
   for m in t:
    if not m.isfile():continue
    h=sha(t.extractfile(m).read())
    idx[h].append(oldref+'::'+arc+'::'+m.name)
    am.append((h,oldref,arc,m.name,x['sha256']))
 except tarfile.TarError:continue
with gzip.open(P/'Recovery/A-ARCHIVE-MEMBERS.tsv.gz','wt',encoding='utf8',newline='') as o:
 w=csv.writer(o,delimiter='\t',lineterminator='\n');w.writerow(['sha256','fixed_commit','archive','member','archive_sha256']);w.writerows(am)
# New accepted seven-file seals are durable once publication readback completes, not duplicated.
for line in (P/'Operations/SEALED-INDEX.tsv').read_text().splitlines():
 f,lane,m,batch,src,obj=line.split('\t');p=Path(f).parent
 for n in ['.lean','.olean','.strict.log','.kernel.log','.accepted','.audit-decls','.guard.tsv']:
  f=p/(m+n)
  if f.exists():idx[sha(f.read_bytes())].append('THIS_COMMIT::'+base+'Continuation-1716-1223/Seals/'+batch+'.tar.gz::'+str(f))
roots=[Path(x) for x in ['h3-xinput-1716','h3-xalloc-1716','h3-small-1716','h3-early-1716-1223','h3-four-1716','h3-root-1716','h3-xinput-1630','h3-xalloc-1630','h3-small-1630','h3-early-1630-1223','h3-four-1630','h3-root-1630','h3-four-1550']]
# Research-only paths. Raw archive blobs from fixed Git, dependency-store and staged duplicate copies excluded.
skipdir={'BlobTransport','store.git','Archives','Recovery','Seals','Migration','Delta','FRecovered','Resume','Providers','ExactCentral','ExactCentral2','ExactSpine','ExactScalar','FirstProvider','LegacySelection','Selection','Replay','Selected','Prior','FullExitInput','FullExit-ResearchInput','OriginalGeneric-ResearchInput','Family-ResearchInput','Grid-ResearchInput'}
suffixes={'.lean','.olean','.server','.private','.ir','.log','.tsv','.json','.jsonl','.sh','.py','.cpp','.c','.h','.txt','.md','.sha256','.accepted','.audit-decls','.csv','.npy','.npz','.bin','.dat','.zmod','.cert','.paths','.ini'}
# Selected restored exact providers which are not yet remote-indexed must never be lost.
extras=[Path(x) for x in ['h3-xinput-1716/ExactCentral','h3-xinput-1716/EarlyBalancedOwners100','h3-small-1716/Delta/PriorUnindexed','h3-small-1716/LegacyRebuilt','h3-early-1716-1223/LegacyRebuilt','h3-xalloc-1716/ExactSpine','h3-xalloc-1716/ExactScalar','h3-root-1716/Divisor86/ExactExtra','h3-recovery-1630/legacy','h3-recovery-1630/legacy-common','h3-recovery-1630/objects']]
# Central actual input manifest/first-provider paths and lane resume directories are retained as files.
def walk(r,extra=False):
 if not r.is_dir():return
 for dr,dirs,files in os.walk(r):
  dirs[:]=[n for n in dirs if not n.startswith('.') and n not in skipdir and not Path(dr,n).is_symlink()]
  for name in files:
   if name.startswith('.') or re.search(r'credential|secret|private.key|auth.json|api.key|token|\.pem$',name,re.I):continue
   f=Path(dr,name)
   if f.is_symlink() or not f.is_file():continue
   if f.suffix not in suffixes and not re.search(r'(SHA256|LEAN.PATH|STATUS|NEXT|METRICS|INPUT|CLOSURE|MANIFEST|PIN|STOP|REPORT|FRONTIER|RECEIPT|QUEUE|SEAL|COMPANION|PROVIDER|README|RECOVERY)',name,re.I):continue
   if re.search(r'(\.tar\.(gz|zst)|\.zip|\.part-?\d+|\.b64)$',name):continue
   yield f
allfiles={}
for d in roots+extras:
 for f in walk(d):allfiles[str(f)]=f
# Extra 1706 restoration, archive metadata, intermediate pending and complete migration script.
for f in [R/'metadata.log',R/'P38-PROVIDERS.tsv',R/'Lagrange-cache.log',R/'Union-cache.log',R/'handoff.py',Path('h3-recovery-1630/F-source-recovery-1706.tsv'),Path('h3-recovery-1630/STD-LEAN-PATH')]:
 if f.exists():allfiles[str(f)]=f
for f in Path('h3-recovery-1630').glob('F-*-inputs.tsv'):allfiles[str(f)]=f
# All data sources read below are research-source and proof files only, not system settings.
new={}; table=[];excluded=[]
for path,f in sorted(allfiles.items()):
 try:b=f.read_bytes()
 except OSError:continue
 # Protect against accidentally saving a literal credential in a text log.
 if f.suffix in {'.lean','.txt','.log','.json','.jsonl','.sh','.py','.md','.tsv'} and re.search(rb'ghp_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|sk-proj-[A-Za-z0-9_-]{30,}|-----BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY-----',b):
  excluded.append(path);continue
 h=sha(b);gh=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 if h in idx:
  st='REMOTE_OR_NEW_SEAL'; loc=idx[h][0]
 elif gh in tree:
  st='DIRECT_GIT_BLOB_MATCH';loc=oldref+'::'+tree[gh][0]
 else:
  st='LOCAL_UNINDEXED_DIFFERENTIAL';loc='THIS_COMMIT::Operations/CUSTODY-DIFF-1716.tar.gz::'+h
  new.setdefault(h,(f,len(b)))
 table.append((path,h,len(b),st,loc))
print('artifact rows',len(table),'new unique',len(new),'raw new bytes',sum(n for f,n in new.values()),'excluded credential-like',len(excluded),flush=True)
out=P/'Operations/CUSTODY-DIFF-1716.tar.gz';buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w:gz') as t:
 for h,(p,n) in sorted(new.items()):
  b=p.read_bytes();assert len(b)==n and sha(b)==h,p
  ti=tarfile.TarInfo(h);ti.size=n;ti.mtime=0;t.addfile(ti,io.BytesIO(b))
raw=buf.getvalue();out.write_bytes(raw);print('compressed',len(raw),flush=True)
with gzip.open(P/'Recovery/LOCAL-CUSTODY-LEDGER.tsv.gz','wt',encoding='utf8',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['original_workspace_path','sha256','bytes','custody','immutable_locator']);w.writerows(table)
(P/'Recovery/CUSTODY-SUMMARY.json').write_text(json.dumps({'rows':len(table),'unique_local_additions':len(new),'raw_new_bytes':sum(n for f,n in new.values()),'compressed_bytes':len(raw),'status':dict(collections.Counter(x[3] for x in table)),'excluded_credential_like_count':len(excluded)},indent=2)+'\n')
