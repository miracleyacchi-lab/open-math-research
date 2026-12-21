from pathlib import Path
import re,collections,itertools,sys,os,hashlib,functools
B=Path.cwd()
W=B/'h3-g9-third-exact'
S=B/'h3-case3a-0925.v4sntP/src'
D=B/'h3-restored-v4'
P=B/'h3-recovery-tools/lean-4.33.1-linux'
A=Path('/tmp/h3-third-wing-a17-first-9Ijcm2')
LOW=Path('/tmp/h3-case3a-divisible-0925')
TWO=Path('/tmp/h3-case3a-two-0941')
HIGHI=Path('/tmp/h3-case3a-high-integer-0941-AleKb8')
COMB=Path('/tmp/h3-case3a-two-high-integer-0941-Fm55bL')
A2=Path('/tmp/h3-third-wing-a17-second-B7e9oL')
artifactDirs=[S.parent/'obj']+[B/x for x in ['h3-complex-instance-native/obj','h3-spine-2247/obj','h3-shared-spine-arithmetic/obj','h3-centered-width-recovery/reduced-rank-budget-I/obj']]+[Path('/tmp/centered-width-recovery/obj')]+[B/x for x in ['h3-centered-next25/obj','h3-centered-next42/obj','h3-centered-next74/obj','h3-g9-third-exact/obj','h3-sixone-eta-overlay/obj','h3-third-legacy-exact/wide-analytic-obj','h3-third-legacy-exact/archive-binary-obj','h3-third-legacy-exact/obj','h3-third-geometry-rehydrate/obj','h3-durable-restart/obj','h3-recovery-publish/ThirdGap','h3-g29-rehydrate/obj','h3-band-rehydrate/obj']]+[A2,A,LOW/'obj',TWO/'obj',HIGHI,COMB,D/'.lake/build/lib/lean',*sorted((D/'.lake/packages').glob('*/.lake/build/lib/lean')),P/'lib/lean']
sourceRoots=[W/'src',S,A2,A,LOW/'src',TWO/'src',HIGHI,COMB,B/'h3-sixone-eta-overlay/src',B/'h3-spine-2247',B/'h3-third-legacy-exact/src',B/'h3-third-legacy-exact/matching-pinned',B/'h3-recovery-publish/ThirdGap',D,D/'.lake/packages/mathlib',*sorted((D/'.lake/packages').glob('*')),P/'src/lean',P/'src/lean/lake']
@functools.lru_cache(None)
def digest(p):
 with p.open('rb') as f: return hashlib.file_digest(f,'sha256').digest()
aux={}
for f in itertools.chain(B.glob('h3-*/**/*.lean'),D.glob('Friedland/**/*.lean'),Path('/tmp/centered-width-recovery').glob('**/*.lean'),LOW.glob('**/*.lean'),TWO.glob('**/*.lean'),HIGHI.glob('**/*.lean'),COMB.glob('**/*.lean')):
 aux.setdefault(f.stem,[]).append(f)
@functools.lru_cache(None)
def sourceFor(m):
 p=Path(*m.split('.')).with_suffix('.lean')
 if '.' not in m:
  fobj=objFor(m)
  if fobj is not None:
   for f in aux.get(m,[]):
    candidate=f.with_suffix('.olean')
    if candidate.is_file() and candidate.stat().st_size==fobj.stat().st_size and (os.path.samefile(candidate,fobj) or digest(candidate)==digest(fobj)):
     return f
   sibling=fobj.parent.parent/'src'/p
   if sibling.is_file():return sibling
 for stem in sourceRoots:
  f=stem/p
  if f.is_file():return f
 if '.' not in m:
  c=aux.get(m,[])
  return next(iter(sorted(c,key=lambda f:(any(y in f.parts for y in ['inputs','sealed','Verified','Checked']), len(f.parts), str(f)))),None)
@functools.lru_cache(None)
def objFor(m):
 p=Path(*m.split('.')).with_suffix('.olean')
 return next((stem/p for stem in artifactDirs if (stem/p).is_file()),None)
tok=re.compile(r'/-|-/|--[^\n]*|(?:public\s+|private\s+|meta\s+)*import(?:\s+all)?\s+([\w.]+)|\bprelude\b|\bmodule\b|[^\s]+')
@functools.lru_cache(None)
def headers(f):
 s=f.read_text(errors='replace')
 comment=0; mods=set(); prelude=False
 for z in tok.finditer(s):
  t=z.group()
  if t=='/-':comment+=1
  elif t=='-/':comment-=1
  elif comment>0 or t.startswith('--'):continue
  elif z[1]:mods.add(z[1])
  elif t=='prelude':prelude=True
  elif t=='module':continue
  else:break
 if not prelude and f.stem not in ('Init','Prelude'):mods.add('Init')
 return mods
def closure(m):
 q=[m]; s=set(); missing=set()
 while q:
  k=q.pop()
  if k in s:continue
  s.add(k); f=sourceFor(k)
  if f is None:missing.add(k);continue
  q.extend(headers(f))
 return s,missing

prefixes=['OfficialAfterThirdWideNonFour','OfficialAfterThirdDirectFour','OfficialAfterThirdAllFour']
supplier='Case3aValidMinimum0925'
def sizes(modules):
 sums=collections.Counter(); misses=[]
 for m in modules:
  p=objFor(m)
  if p is None:misses.append(m);continue
  for suffix in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
   f=p.with_suffix(suffix)
   if f.is_file():sums[suffix]+=f.stat().st_size
 return sums,misses

import csv
root_positions=['OfficialAfterThirdWideNonFour','OfficialAfterThirdDirectFour','OfficialAfterThirdAllFour']
frozen,frozen_missing=closure(supplier)
cs=[closure(m) for m in root_positions]
assert not frozen_missing and not any(h for _,h in cs)
w,d,a=(c|frozen for c,_ in cs)
delta_sets=[('wide-to-direct',w,d),('direct-to-all',d,a),('wide-to-all',w,a)]
br=[('direct-to-a4','FourAllGapThree106'),
    ('direct-to-a5-full','ThirdFiveDirectGrid103'),
    ('direct-to-a5-short','ThirdFourFiveSmall103','ThirdFourFiveSmallRoutes103'),
    ('direct-to-a5-large','ThirdFiveGridAssembly103','ThirdCanonicalActualPacketWidth103')]
for name,*mods in br:
 extra=set()
 for m in mods:
  xs,holes=closure(m)
  assert not holes,holes
  extra |= xs
 delta_sets.append((name,d,d|extra))
def rel(p):
 if p is None:return ''
 try:return str(p.relative_to(B))
 except ValueError:return '@stage/'+p.parent.name+'/'+p.name
def paths(m):
 f=objFor(m)
 if f is None:
  raise ValueError('missing active artifact: '+m)
 for kind in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
  p=f.with_suffix(kind)
  if p.is_file():yield kind,p
def relation(src,active):
 if src is None:return 'no-source'
 pair=src.with_suffix('.olean')
 if pair.is_file() and pair.stat().st_size==active.stat().st_size and (os.path.samefile(pair,active) or digest(pair)==digest(active)):
  return 'matching-olean-beside-source'
 return 'active-source-header-estimate'
summ=[]
if '--summary' not in sys.argv:
 out=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
 out.writerow(['transition','direction','module','family','artifact_kind','bytes','sha256','active_relative_artifact','relative_source_header','source_sha256','source_binding'])
for label,prev,nxt in delta_sets:
 for direction,modules in [('added',nxt-prev),('removed',prev-nxt)]:
  sums=collections.Counter()
  for m in sorted(modules):
   src=sourceFor(m)
   active=objFor(m)
   for kind,p in paths(m):
    group='mathlib' if m.startswith('Mathlib.') else 'other'
    sums[group,kind]+=p.stat().st_size
    sums['artifact_files','count']+=1
    if '--summary' not in sys.argv:
     out.writerow([label,direction,m,group,kind,p.stat().st_size,digest(p).hex(),rel(p),rel(src),digest(src).hex() if src else '',relation(src,active)])
  summ.append((label,direction,len(modules),sums['artifact_files','count'],sums['other','.olean'],sum(sums['mathlib',k] for k in ('.olean','.olean.private','.olean.server','.ir','.ir.sig')),sum(sums[f,k] for f in ('mathlib','other') for k in ('.olean.private','.olean.server')),sum(sums[f,k] for f in ('mathlib','other') for k in ('.ir','.ir.sig'))))
if '--summary' in sys.argv:
 out=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
 out.writerow(['transition','direction','module_count','file_count','nonmathlib_olean_bytes','all_mathlib_asset_bytes','server_and_private_olean_bytes','all_ir_and_sig_bytes'])
 out.writerows(summ)
