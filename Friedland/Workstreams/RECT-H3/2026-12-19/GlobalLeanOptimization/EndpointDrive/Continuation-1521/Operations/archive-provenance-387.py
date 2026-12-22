#!/usr/bin/env python3
"""Read archived module pin metadata; write exact per-module custody, no extraction."""
from pathlib import Path
from collections import defaultdict
from urllib.parse import quote
import csv,hashlib,io,re,subprocess,tarfile
R=Path.cwd().resolve(); D=R/'h3-scope-1521'; P=R/'h3-publish-1521/OfficialReplay/Recovery'
G=R/'h3-scope-1444/unseen-meta'; snapshot='6a516fe338121c4f2c4e129bbe2f2cfb9633955b'
prefix='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
base='https://github.com/miracleyacchi-lab/open-math-research/blob/'
def rows(p):return list(csv.DictReader(p.open(),delimiter='\t'))
def sha(x):return hashlib.sha256(x).hexdigest()
def url(commit,path): return base+commit+'/'+quote(path,safe='/')
git={}
for ln in subprocess.check_output(['git','-C',str(G),'ls-tree','-r',snapshot]).decode().splitlines():
 mode,p=ln.split('\t'); git[p]=mode.split()[-1]
def gitlinks(commit,p):
 return [(commit,path,h,url(commit,path)) for path,h in git.items() if path==p or path.startswith(p+'.part')]
def actual_git_at_snap(p):return gitlinks(snapshot,p)
object_rows={x['module']:x for x in rows(P/'Closed387/closure.tsv')}
wanted={x['module']:x['object_sha256'] for x in object_rows.values() if x['header_source']!='standard boundary'}
archives={}; evidence=defaultdict(list); tentative=defaultdict(list)
for checkpoint in sorted(R.glob('h3-publish-*/CHECKPOINTS.tsv')):
 wave=checkpoint.parent.name.rsplit('-',1)[1]
 if int(wave)>1521:continue
 for rec in rows(checkpoint):
  mods=set(rec.get('modules','').split(',')); location=rec.get('archive',''); h=rec.get('archive_sha256','')
  if not location or len(h)!=64:continue
  if mods and not mods.intersection(wanted) and any(m for m in mods):continue
  if not mods.intersection(wanted) and not any(k in location.lower() for k in ('early','third','legacy','scope','anchor')):continue
  # Existing published archival paths are located in the already fetched fixed tree.
  gp=prefix+'Continuation-'+wave+'/'+location
  linked=actual_git_at_snap(gp)
  commit=rec.get('commit','')
  if not linked and len(commit)==40 and wave in ('0412','0453'):
   linked=[(commit,gp,'',url(commit,gp))]
  pack=checkpoint.parent/location
  try:
   parts=[pack] if pack.is_file() else sorted(pack.parent.glob(pack.name+'.part*'))
   if not parts:continue
   data=b''.join(x.read_bytes() for x in parts)
   if sha(data)!=h:continue
   ok=0
   with tarfile.open(fileobj=io.BytesIO(data),mode='r:*') as tar:
    for item in tar:
     n=Path(item.name).name; m=n.removesuffix('.olean')
     if not item.isfile() or not n.endswith('.olean') or m not in wanted:continue
     raw=tar.extractfile(item).read()
     if sha(raw)!=wanted[m]:continue
     k=f'Continuation-{wave}/{location}';ok+=1
     evidence[m].append((k,item.name,'archive-member SHA verified' if linked else 'current local seal member SHA verified; remote publication pending'))
   if ok:
    archives[k]=(h,linked,wave,location)
  except (OSError,tarfile.TarError):continue
# Reuse exact original extracted-index records instead of reopening old zstd containers.
raw_git={}
for ln in (R/'h3-scope-1444/UNSEEN-DIFF-HEADERS.local').read_text().splitlines():
 if re.fullmatch('[0-9a-f]{40}',ln): cm=ln
 elif '\t' in ln:
  meta,pa=ln.split('\t',1)
  if len(meta.split())==5:raw_git[pa]=(cm,meta.split()[3])
def fixed_parts(name):
 r=[]
 for p,(c,h) in raw_git.items():
  b=Path(p).name
  if b==name or b.startswith(name+'.part'):
   r.append((c,p,h,url(c,p)))
 return sorted(r,key=lambda e:e[1])
def add_origin_archive(k,name,digest):
 parts=fixed_parts(name); archives[k]=(digest,parts,'fixed original',name); return parts
A=R/'h3-1012-early/targeted-archives'
for ar in rows(R/'h3-1012-early/ORIGINAL-OBJECT-CUSTODY.tsv'):
 m=ar['module']
 if wanted.get(m)!=ar['sha256']:continue
 name=ar['archive']; file=A/name
 k='original/'+name
 if k not in archives:
  h=sha(file.read_bytes()) if file.is_file() else ''
  add_origin_archive(k,name,h)
 evidence[m].append((k,ar['member'],'prior exact archive-member custody SHA'))
for key,leaf,record,archive_sha in [
 ('legacy223-original','third-legacy223-closed-pinned.tar.zst','65631087cc915c0f7856bf9856c39948cb2a9014','4e0cc97d1609b80a544d333461c70cf17f5e21883828bd1f819c343f43b85580'),
 ('wing4-original','third-wing4-pinned.tar.zst','59f61ab5e2ea9e8492de6509b0bfbaa77ff9cbe2','dfd29924e6962bd88a40506c5e0494eb13d1e583b2266a8db3276c19b3165f7a')]:
 pins=next((R/'h3-0857-early'/key).glob('*CACHE-SHA256'))
 links=[(c,p,h,url(c,p)) for p,(c,h) in raw_git.items() if h==record]
 k='historic/'+leaf; archives[k]=(archive_sha,links,'receipt pointer; archived bytes stored at recovery','original:'+leaf)
 for l in pins.read_text().splitlines():
  fs=l.split()
  if len(fs)!=2 or not fs[1].endswith('.olean'):continue
  h,member=fs; m=Path(member).stem
  if wanted.get(m)==h:evidence[m].append((k,member,'historical constituent receipt exact SHA; Git pointer is receipt, not an independently located binary archive'))
# The retained historical residual endpoint is preserved in the explicitly identified original native cache.
ep='endpoint-receipts.tar.zst'
k='original/'+ep
add_origin_archive(k,ep,'6ccf0728482e32ea1fb7c5b38f3c249765bd82296cd94b7c0af1ef5cc6381c01')
evidence['ThirdFiniteAllocationGridResidualNext'].append((k,'h3-durable-restart/sealed/ThirdFiniteAllocationGridResidualNext-09125fd35861a81e4639f090a811bd973c71c3a864f92a093499dce647b957b8/ThirdFiniteAllocationGridResidualNext.olean','prior exact endpoint archive-member custody SHA'))
# RestoredAllocationBatches existing raw Git capsule: references only; current proof inputs are identified in independent custody index.
add_origin_archive('original/RestoredAllocationBatches.tar.gz','RestoredAllocationBatches.tar.gz','')
add_origin_archive('original/core-roster-and-queue.tar.zst','core-roster-and-queue.tar.zst','37cbae04879514f56778e5008992d0a2e71cd7403346df14a5edc2151021a812')
for idx in rows(R/'h3-scope-1444/fresh-archives/core-roster-and-queue.387-CUSTODY.tsv'):
 m=Path(idx['member']).stem
 if wanted.get(m)==idx['sha256']:evidence[m].append(('original/core-roster-and-queue.tar.zst',idx['member'],'prior exact packed member SHA'))
with (D/'387-ARCHIVE-GIT-POINTERS.tsv').open('w') as f:
 print('archive_id\tarchive_sha256\tprovenance_class\tlabel\tGit_commit\tGit_path\tGit_blob\timmutable_Git_URL',file=f)
 for k,(h,ps,w,l) in sorted(archives.items()):
  for c,p,g,u in (ps or [('','','','')]):print(k,h,w,l,c,p,g,u,sep='\t',file=f)
with (D/'387-MODULE-PROVENANCE.tsv').open('w') as f:
 print('module\tobject_sha256\texact_selected_relative_object\tactual_binary_header_kind\tcustody_relationship\tarchive_id\tarchive_member',file=f)
 for m,obj in sorted(object_rows.items()):
  ev=evidence.get(m) or [('', '', 'stdlib immediate boundary; exact selected toolchain file' if obj['header_source']=='standard boundary' else 'selected bytes + actual binary header/K contour; no per-member archive pin found by this inventory')]
  for ar,member,k in sorted(set(ev)):
   print(m,obj['object_sha256'],obj['object_path'],obj['header_source'],k,ar,member,sep='\t',file=f)
print('modules',len(object_rows),'research with exact archive/receipt evidence',len(set(wanted)&set(evidence)),'archives',len(archives),'remote archives',sum(bool(z[1]) for z in archives.values()))
