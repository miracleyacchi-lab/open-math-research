from pathlib import Path
import os,csv,hashlib,collections,gzip,tarfile,io,re,json,sys
R=Path('h3-migration-1716'); D=Path('h3-recovery-1630'); P=Path('h3-publish-1716-1223'); OLD=Path('h3-publish-1630-1223')
base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
ref='3a4d84c75f8e945eac5ae8aceb9b815e18592399'
root=D/'P50/contents/h3-root-1140/FiveM18Fresh'
def sh(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(name,header,rows):
 path=P/name;path.parent.mkdir(parents=True,exist_ok=True)
 op=gzip.open if path.suffix=='.gz' else open
 with op(path,'wt',encoding='utf8',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(header);w.writerows(rows)
 return path
def read(p):
 with p.open(errors='replace') as f: return list(csv.DictReader(f,delimiter='\t'))
paths=set(D.joinpath('all-paths.txt').read_text().splitlines())
split_paths={p.split('.part-',1)[0] for p in paths if '.part-' in p}
sources=collections.defaultdict(list); objs=collections.defaultdict(list)
for p in paths:
 if p.startswith('Friedland/Workstreams/RECT-H3/'):
  if p.endswith('.lean'):sources[Path(p).stem].append(p)
  if p.endswith('.olean'):objs[Path(p).stem].append(p)
# Map fixed historically sealed artifacts from receipts. This is not verified archive extraction:
# status remains receipt-pinned until member hashes are actually read.
receipt=collections.defaultdict(set); source_receipt=collections.defaultdict(set); archives=collections.defaultdict(set)
for q in sorted((R/'Metadata').rglob('*.tsv')):
 rel=str(q.relative_to(R/'Metadata')); cont=rel.split('/')[0]
 try: rows=read(q)
 except (UnicodeError,csv.Error):continue
 for x in rows:
  n=x.get('module',''); h=x.get('object_sha256') or x.get('olean_sha256') or ''
  s=x.get('source_sha256') or ''
  a=x.get('archive','')
  if a and not a.startswith('/'):
   arc=base+cont+'/'+a
   if arc in paths or arc in split_paths: pass
   elif (base+str(Path(rel).parent)+'/'+a) in paths:arc=base+str(Path(rel).parent)+'/'+a
   else:continue
   ah=x.get('archive_sha256') or ''
   if re.fullmatch('[0-9a-f]{64}',ah):archives[ah].add(arc)
   if n and re.fullmatch('[0-9a-f]{64}',h):
    receipt[(n,h)].add((arc,base+rel,s))
    if re.fullmatch('[0-9a-f]{64}',s):source_receipt[(n,s)].add((arc,base+rel,h))
# Include previously accepted 1630 exact receipts (we verified each remote blob).
for a in read(OLD/'ACCEPTANCE.tsv'):
 n=a['module']; h=a['object_sha256']; s=a['source_sha256'];arc=base+'Continuation-1630-1223/Seals/'+a['archive_batch']+'.tar.gz'
 receipt[(n,h)].add((arc,base+'Continuation-1630-1223/ACCEPTANCE.tsv',s));source_receipt[(n,s)].add((arc,base+'Continuation-1630-1223/ACCEPTANCE.tsv',h))
# Exact compact selected root archive, existing recovery and pending archive: verified local part data.
exact_refs=collections.defaultdict(list); archive_map=[]
def members(data,remote,origin,expected_hash=None):
 ah=hashlib.sha256(data).hexdigest()
 if expected_hash:assert ah==expected_hash,(remote,ah,expected_hash)
 with tarfile.open(fileobj=io.BytesIO(data)) as t:
  count=0
  for m in t:
   if not m.isfile():continue
   f=t.extractfile(m); h=hashlib.sha256(f.read()).hexdigest()
   exact_refs[h].append((remote,m.name,origin))
   count+=1
 archive_map.append((remote,ah,len(data),count,origin))
def split_archive(manifest,container,remote,origin):
 data=b''
 for line in manifest.read_text().splitlines():
  h,n=line.split(maxsplit=1); p=container/Path(n).name
  b=p.read_bytes(); assert hashlib.sha256(b).hexdigest()==h,(p,h)
  data+=b
 members(data,remote,origin)
# Known remote readbacks with explicit part manifests:
for m in sorted((OLD/'Seals').glob('*.parts.sha256')):
 split_archive(m,m.parent,base+'Continuation-1630-1223/Seals/'+m.name.removesuffix('.parts.sha256')+'.tar.gz','prior remote readback 1630')
for m in [OLD/'Operations/RESUME-1630.parts.sha256',OLD/'Recovery/EXACT-REBUILT-1630.parts.sha256']:
 split_archive(m,m.parent,base+'Continuation-1630-1223/'+str(m.relative_to(OLD)).removesuffix('.parts.sha256')+'.tar.gz','prior remote readback 1630')
split_archive(D/'P50/EXACT-CLOSURE-P50-1140.parts.sha256',D/'P50',base+'Continuation-1140-1223/OfficialReplay/FiveM18/EXACT-CLOSURE-P50-1140.tar.gz','remote readback 1630')
for m in (D/'F-archives').glob('*/*.parts.sha256'):
 split_archive(m,m.parent,base+'Continuation-'+m.parent.name+'-1223/Seals/'+m.name.removesuffix('.parts.sha256')+'.tar.gz','remote part and member check')
for m in (R/'Archives').rglob('*.parts.sha256'):
 rel=str(m.relative_to(R/'Archives'));arc=rel.removesuffix('.parts.sha256')
 if not arc.endswith('.tar.gz'):arc+='.tar.gz'
 split_archive(m,m.parent,base+arc,'remote part and member check 1716')
# Local archive files whose full digest matches frozen remote archive receipt.
roots=[p for p in Path('.').glob('h3-*') if p.is_dir() and '-toolchain-' not in p.name and p not in (P,OLD,D,R)]
skip={'mathlib','toolchain','research-tree','.git','.lake','.codex','.agents','.aws','V24','F-archives','Archives','Metadata'}
def walk(root):
 for dr,dirs,files in os.walk(root):
  dirs[:]=[n for n in dirs if n not in skip and not n.startswith('.') and not Path(dr,n).is_symlink()]
  for n in files:
   if n.startswith('.') or any(s in n.lower() for s in ('secret','credential','private_key','token','auth.json','.pem')):continue
   f=Path(dr,n)
   if f.is_file() and not f.is_symlink():yield f
# No new Lean source or proof file is re-generated here.
local=collections.defaultdict(list); local_source=collections.defaultdict(list); all_files=[]
for d in roots+[D]:
 if d==D: ds=[D/'objects',D/'legacy',D/'legacy-common',D/'prior-E-seals',D/'root-seals',D/'P50/contents']
 else:ds=[d]
 for sub in ds:
  if not sub.is_dir():continue
  for f in walk(sub):
   if f.suffix=='.tar.gz' or f.name.endswith('.tar.gz'):
    h=sh(f)
    if h in archives:
     for a in sorted(archives[h])[:1]:
      if not any(x[0]==a for x in archive_map):members(f.read_bytes(),a,'full archive SHA from frozen checkpoint',h)
   if f.suffix not in ('.olean','.lean'):continue
   try:h=sh(f)
   except OSError:continue
   if f.suffix=='.olean':local[f.stem].append((h,str(f)))
   else:local_source[f.stem].append((h,str(f)))
# Standard main and companion exact status, no re-elaboration.
stdrows=[]
for typ,fn in [('main','ACTUAL-FINAL-CLOSURE.tsv'),('companion','ACTUAL-FINAL-COMPANIONS.tsv')]:
 for a in read(root/fn):
  if not a['provider'].startswith('h3-toolchain-0330/'):continue
  p=Path(a['provider']);h=a['sha256']; got=sh(p) if p.is_file() else ''
  stdrows.append((typ,a['module'],a['provider'],h,got,'exact' if got==h else ('mismatch' if got else 'missing')))
write('Recovery/P50-STANDARD-VERIFY.tsv.gz',['kind','module','provider','expected_sha256','actual_sha256','status'],stdrows)
res=[]; target=[]
for a in read(root/'ACTUAL-FINAL-CLOSURE.tsv'):
 if a['kind']!='research':continue
 n=a['module'];h=a['sha256'];exact=[p for x,p in local[n] if x==h]; different=[(x,p) for x,p in local[n] if x!=h]
 rec=sorted(receipt[(n,h)]);refx=exact_refs[h]
 knownsrc=sorted({x[2] for x in rec if x[2]})
 src_local=[(s,p) for s,p in local_source[n] if s in knownsrc or exact_refs[s]]
 status='EXACT_LOCAL' if exact else ('REMOTE_MEMBER_SHA_VERIFIED' if refx else ('RECEIPT_PINNED_ARCHIVE_UNREAD' if rec else ('DIRECT_CANDIDATE_UNREAD' if sources[n] or objs[n] else 'UNLOCATED')))
 res.append((n,h,a['provider'],a['immediate_imports'],a['module_flag'],a['header_provenance'],status,' | '.join(exact),' | '.join(f'{x} {p}' for x,p in different),' | '.join(f'{x} {p}' for x,p in src_local),' | '.join(f'{ref}::{p}::{member}::{ori}' for p,member,ori in refx),' | '.join(f'{ref}::{p}::{met}::{s}' for p,met,s in rec),' | '.join(sorted(objs[n])),' | '.join(sorted(sources[n]))))
 for p,member,ori in refx:target.append((n,h,'object',p,member,ori))
write('Recovery/P50-RESEARCH-LEDGER.tsv.gz',['module','expected_sha256','original_provider','immediate_imports','module_flag','header_provenance','status','exact_local','wrong_hash_quarantine','pinned_local_source','verified_remote_archive_member','receipt_pinned_candidate','direct_olean_candidates','direct_source_candidates'],res)
write('Recovery/VERIFIED-REMOTE-MEMBERS.tsv.gz',['sha256','fixed_commit','remote_archive','member','evidence'],[(h,ref,p,m,ori) for h,lst in sorted(exact_refs.items()) for p,m,ori in lst])
write('Recovery/REMOTE-ARCHIVE-INDEX.tsv',['archive','sha256','bytes','members','verification'],archive_map)
write('Recovery/HISTORICAL-RECEIPT-INDEX.tsv.gz',['module','object_sha256','fixed_commit','archive','receipt_path','source_sha256'],[(n,h,ref,p,met,s) for (n,h),lst in sorted(receipt.items()) for p,met,s in sorted(lst)])
# All local actual proof sources/object references, including wrong versions; do not copy incompatible files into root.
local_rows=[]
for t,index in [('olean',local),('lean',local_source)]:
 for n,lst in sorted(index.items()):
  for h,p in lst:
   found=exact_refs.get(h,[])
   rec=receipt.get((n,h),[]) if t=='olean' else source_receipt.get((n,h),[])
   st='VERIFIED_ARCHIVE' if found else ('RECEIPT_PINNED' if rec else 'LOCAL_ONLY_OR_UNINDEXED')
   local_rows.append((t,n,h,p,st,' | '.join(f'{ref}::{a}::{m}' for a,m,_ in found),' | '.join(f'{ref}::{a}::{m}' for a,m,_ in rec)))
write('Recovery/LOCAL-RESEARCH-BYTES.tsv.gz',['type','module','sha256','local_path','status','verified_archive_refs','receipt_refs'],local_rows)
stats={'standard':dict(collections.Counter((t+':'+st) for t,_,_,_,_,st in stdrows)),'research':dict(collections.Counter(x[6] for x in res)),'research_with_receipt':sum(bool(x[11]) for x in res),'research_verified_archive_member':sum(bool(x[10]) for x in res),'local_proof_file_rows':len(local_rows),'local_distinct_sha':len({x[2] for x in local_rows}),'archive_read_members':sum(x[3] for x in archive_map)}
(P/'Recovery/INVENTORY-SUMMARY.json').write_text(json.dumps(stats,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(stats,ensure_ascii=False,indent=2))
