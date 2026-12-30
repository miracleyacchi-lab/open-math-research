"""Verify observed serialized-header modules against immutable pinned manifests.
Output path fields relative to workspace. No target elaboration or proof checks.
"""
from pathlib import Path
import os,sys,json,csv,hashlib,collections
ROOT=Path(os.environ.get('H3_RESTORE_WORKSPACE',str(Path(__file__).resolve().parents[2]))).resolve()
C=ROOT/'h3-dot-integration-candidates'; B=ROOT/'h3-dot-base-recovery/base'; P=ROOT/'h3-dot-parent-restores'; D=ROOT/'h3-dot-base-recovery/restore-custody'
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def manifest(p):
 o={}
 for l in p.read_text().splitlines():
  if l.strip():h,n=l.split('  ',1);o[n.removeprefix('./')]=h
 return o
def rel(p):return str(p.relative_to(ROOT))
def get_index():
 o={}
 for f in (D/'archive-index').glob('*.members.tsv'):
  for l in f.read_text().splitlines():
   a=l.split(maxsplit=5)
   if len(a)==6:o.setdefault(a[5].removeprefix('./'),[]).append(f.name.removesuffix('.members.tsv')+'.tar.zst')
 return o
routes={r['module']:r for r in csv.DictReader((D/'routes65.tsv').open(),delimiter='\t')}; reg={r['name']:r for r in csv.DictReader((D/'registry.tsv').open(),delimiter='\t')};idx=get_index()
res={}
for obj,mp,prefix,arch in [(B/'cache/objects',B/'prev/objects.sha256','objects/','H3_U4_Objects950.tar.zst'),(B/'fc/selected-objects',B/'fc/objects979.sha256','','H3_FC_Root979.zip:objects979.tar.zst'),(B/'now/selected-objects',B/'now/objects.sha256','','H3_U2_Senders1011.zip:objects1011.tar.zst'),(B/'scope/bin',B/'scope/SHA256SUMS','bin/','H3_Reduction993.zip'),(B/'arch/u2',B/'arch/SHA256SUMS','u2/','H3_Join992_U2_996.zip'),(B/'prev/oldlink',B/'prev/oldlink/verified.sha256','','H3_U4_Recovery951.zip:oldlink'),(P/'1114-flat-objects',P/'H3_U2_Main1114/objects.sha256','','H3_U2_Main1114.zip:objects1114.tar.zst')]:
 res[obj]=(mp,manifest(mp),prefix,arch)
for p in list(P.glob('H3_*'))+list((ROOT/'h3-dot-2039').glob('friedland/h3/recovery-20261230/U2-2039/unpacked')):
 if (p/'objects').is_dir() and (p/'SHA256SUMS').is_file():
  mp=p/'SHA256SUMS';res[p/'objects']=(mp,manifest(mp),'objects/',p.name+'.zip' if p.name!='unpacked' else 'H3_V24_U2_2039.zip')
def expected(mod,p):
 if p.parent in res:
  mp,m,pr,a=res[p.parent];key=pr+p.name;return m[key],rel(mp),a,key
 if p.parent==B/'old' and mod=='Joined992':
  mp=B/'arch/Joined992.sha256';return manifest(mp)[p.name],rel(mp),'H3_Join992_U2_996.zip:Joined992.olean.zst',p.name
 if p.parent in [B/'old/parent',B/'v/check65/local-objects']:
  if mod in routes:
   r=routes[mod];loc=r['location'];fam=r['source'];mem=('H3Work/'+loc if fam=='common' else 'local63/'+loc if fam=='pooled' else 'pinned65/'+mod+'.olean');a=idx[mem][0] if fam in ['common','pooled'] and len(idx[mem])==1 else 'H3_Proofs65.zip';return r['sha256'],rel(D/'routes65.tsv'),a,mem
  r=reg[mod];loc=r['path'];fam=r['family'];a={'previous':'H3_U4_Recovery951.zip','delta':'H3_Join992_U2_996.zip','cache':'H3_U4_Objects950.tar.zst','env':'H3_Proofs65.zip:LeanProofs65.tar.zst'}[fam]
  if loc.startswith('restored133/'):a='H3_U1_Handoff.zip (or byte-identical H3_Range117_Lean.zip)'
  elif loc.startswith('h3pack/'):a='H3_U1_Handoff.zip'
  elif loc.startswith('G49/'):a='H3_Grid10_65.zip:CheckedG65.tar.zst'
  elif loc.startswith('final65/') or loc.endswith('/Perfect65.olean'):a='H3_Joined65.zip'
  return r['sha256'],rel(D/'registry.tsv'),a,loc
 raise ValueError(('unmapped',mod,p))
inputs=[Path(x) for x in sys.argv[1:]] or [C/'actual-project-import-closure.json'];g={};roots=[];unresolved=set();std=set();missing=set()
for f in inputs:
 m=json.load(f.open());roots.extend(m['roots']);unresolved.update(m['unknown_project']);std.update(m['stdlib_direct']);missing.update(m['missing_stdlib_direct'])
 for n,p in m['project'].items():
  if n in g and g[n]!=p:raise ValueError(('graph collision',n,g[n],p))
  g[n]=p
unresolved-=g.keys()
rows=[]
# Keep already sealed immutable exact-file evidence; fresh byte checks only for new paths.
cache={};cache_sources=[]
for file in [Path(x) for x in os.environ.get('H3_CACHE_SELECTIONS','').split(':') if x]:
 cache_sources.append({'path':rel(file),'sha256':sha(file)})
 if file.suffix=='.json':
  for v in json.load(file.open())['project']:cache[v['path']]=(v['sha256'],v['bytes'],v['resolved_path'],rel(file))
 else:
  for v in csv.DictReader(file.open(),delimiter='\t'):cache[v['provider_relative']]=(v['sha256'],int(v['bytes']),v['real_provider_relative'],rel(file))
for mod,item in sorted(g.items()):
 p=Path(item['path']);ex,m,a,k=expected(mod,p)
 c=cache.get(rel(p));reuse=c is not None and c[:3]==(ex,item['bytes'],rel(p.resolve())) and p.stat().st_size==item['bytes']
 h=c[0] if reuse else sha(p)
 if h!=ex or p.stat().st_size!=item['bytes']:raise ValueError(('observed SHA or size mismatch',mod,h,ex,item['bytes']))
 rows.append({'module':mod,'sha256':h,'bytes':item['bytes'],'path':rel(p),'resolved_path':rel(p.resolve()),'manifest':m,'archive':a,'member':k,'imports':item['imports'],'sha_evidence':c[3] if reuse else 'fresh observed SHA'})
report={'schema':'h3-selected-project-header-custody-v1','inputs':[rel(p) for p in inputs],'roots':list(dict.fromkeys(rel(Path(p)) for p in roots)),'verified_count':len(rows),'verified_bytes':sum(r['bytes'] for r in rows),'unknown_project':sorted(unresolved),'stdlib_direct':sorted(std),'missing_stdlib_direct':sorted(missing),'cache_sources':cache_sources,'cached_sha_count':sum(r['sha_evidence']!='fresh observed SHA' for r in rows),'fresh_sha_count':sum(r['sha_evidence']=='fresh observed SHA' for r in rows),'status':'Observed object SHA checked against exact archived manifest, immutable prior exact path evidence reused where identical; header closure only, not independent kernel validation','project':rows}
print(json.dumps(report,indent=2))
