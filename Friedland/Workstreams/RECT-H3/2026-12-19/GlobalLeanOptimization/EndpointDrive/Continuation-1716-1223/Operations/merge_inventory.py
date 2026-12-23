from pathlib import Path
import csv,gzip,collections,hashlib,os,json,tarfile,io
R=Path('h3-migration-1716'); P=Path('h3-publish-1716-1223/Recovery')
B=R/'P50-Bulk'; base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/';ref='d1e45efc5e4aff5beaab23bdcc9b913345866571'
def read(p):
 p=Path(p);op=gzip.open if p.suffix=='.gz' else open
 with op(p,'rt',encoding='utf8') as f:return list(csv.DictReader(f,delimiter='\t'))
def write(p,heads,rows):
 p=Path(p);op=gzip.open if p.suffix=='.gz' else open
 with op(p,'wt',encoding='utf8',newline='') as f:
  w=csv.DictWriter(f,fieldnames=heads,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
mr=read(P/'VERIFIED-REMOTE-MEMBERS.tsv.gz')
mr += [dict(sha256=x['sha256'],fixed_commit=x['commit'],remote_archive=x['archive'],member=x['member'],evidence='full archive and part SHA checked 1716 bulk') for x in read(B/'ALL-ARCHIVE-MEMBERS.tsv.gz')]
L=R/'P50-LegacyBulk'
mr += [dict(sha256=x['sha256'],fixed_commit=x['commit'],remote_archive=x['archive'],member=x['member'],evidence='legacy verified archive or parts') for x in read(L/'ALL-ARCHIVE-MEMBERS.tsv')]
mr += [dict(sha256=x['sha256'],fixed_commit=x['commit'],remote_archive=x['archive'],member=x['member'],evidence='legacy exact target member SHA') for x in read(L/'VERIFIED-MEMBERS.tsv')]
ar=read(P/'REMOTE-ARCHIVE-INDEX.tsv')
ar += [dict(archive=x['archive'],sha256=x['sha256'],bytes=x['bytes'],members='see member index',verification='full archive and part SHA checked 1716 bulk') for x in read(B/'ARCHIVES.tsv') if x['status']=='exact']
ar += [dict(archive=x['archive'],sha256=x['sha256'],bytes=x['bytes'],members='see member index',verification=x['status']) for x in read(L/'ARCHIVES.tsv') if x['sha256']]
# A original archive-member mapping. Content bytes and original target pin were checked; the fixed old tree is independently available.
A=Path('h3-xinput-1716')
if (A/'RESTORE-1716.tsv').exists():
 for x in read(A/'RESTORE-1716.tsv'):
  p=x['archive_member_or_original_path']
  if '::' not in p:continue
  arc,member=p.split('::',1)
  local=A/'ExactCentral'/(x['module']+'.olean')
  if not local.exists() or sha(local)!=x['sha256']:continue
  mr.append(dict(sha256=x['sha256'],fixed_commit=ref,remote_archive=base+arc,member=member,evidence='exact original member SHA checked A1716'))
# Merge duplicates by immutable locator+SHA
unique={}
for x in mr:unique[(x['sha256'],x['fixed_commit'],x['remote_archive'],x['member'])]=x
mr=list(unique.values())
write(P/'VERIFIED-REMOTE-MEMBERS.tsv.gz',list(mr[0]),mr)
# archive index unique on archive/path (same bytes across fixed commits); prefer full digest, check conflict.
unique={}
for x in ar:
 if x['archive'] in unique and unique[x['archive']]['sha256']!=x['sha256']:raise ValueError(x['archive'])
 unique[x['archive']]=x
ar=list(unique.values());write(P/'REMOTE-ARCHIVE-INDEX.tsv',list(ar[0]),ar)
idx=collections.defaultdict(list)
for x in mr:idx[x['sha256']].append(x)
rows=read(P/'P50-RESEARCH-LEDGER.tsv.gz')
loc=collections.defaultdict(set)
for x in rows:
 for p in x['exact_local'].split(' | '):
  if p:loc[x['module']].add(p)
for d in [B/'objects',L/'objects',A/'ExactCentral',A/'EarlyBalancedOwners100',Path('h3-small-1716'),Path('h3-early-1716-1223'),Path('h3-xalloc-1716'),Path('h3-four-1716'),Path('h3-root-1716')]:
 if not d.is_dir():continue
 for dr,dirs,files in os.walk(d):
  dirs[:]=[n for n in dirs if n not in ('BlobTransport','Archives','Recovery','.git','store.git') and not n.startswith('.') and not Path(dr,n).is_symlink()]
  for n in files:
   if n.endswith('.olean'):loc[Path(n).stem].add(str(Path(dr,n)))
for x in rows:
 p0=x['expected_sha256']; matches=[]; wrong=[]
 for p in sorted(loc[x['module']]):
  f=Path(p)
  if f.exists():
   h=sha(f)
   (matches if h==p0 else wrong).append(p if h==p0 else h+' '+p)
 x['exact_local']=' | '.join(matches)
 if wrong:x['wrong_hash_quarantine']=' | '.join(sorted(set(wrong+x['wrong_hash_quarantine'].split(' | '))-{''}))
 if p0 in idx:
  x['verified_remote_archive_member']=' | '.join(v['fixed_commit']+'::'+v['remote_archive']+'::'+v['member']+'::'+v['evidence'] for v in idx[p0])
 if matches:x['status']='EXACT_LOCAL'
 elif idx[p0]:x['status']='REMOTE_MEMBER_SHA_VERIFIED'
 elif x['receipt_pinned_candidate']:x['status']='RECEIPT_PINNED_ARCHIVE_UNREAD'
 elif x['direct_olean_candidates'] or x['direct_source_candidates']:x['status']='DIRECT_CANDIDATE_UNREAD'
 else:x['status']='UNLOCATED'
write(P/'P50-RESEARCH-LEDGER.tsv.gz',list(rows[0]),rows)
stats=json.loads((P/'INVENTORY-SUMMARY.json').read_text());stats['research']=dict(collections.Counter(x['status'] for x in rows));stats['research_verified_archive_member']=sum(bool(x['verified_remote_archive_member']) for x in rows);stats['archive_read_members']=len(mr);stats['p50_bulk_archives_exact']=sum(x['status']=='exact' for x in read(B/'ARCHIVES.tsv'));stats['p50_bulk_objects_exact']=len(list((B/'objects').glob('*.olean')));stats['legacy_bulk_objects_exact']=len(list((L/'objects').glob('*.olean')));stats['legacy_bulk_archives_checked']=sum(bool(x['sha256']) for x in read(L/'ARCHIVES.tsv'))
(P/'INVENTORY-SUMMARY.json').write_text(json.dumps(stats,ensure_ascii=False,indent=2)+'\n');print(stats)
