from pathlib import Path
import re,collections,itertools,sys,os,hashlib,functools
B=Path.cwd()
W=B/'h3-g9-third-exact'
S=B/'h3-case3a-0925.v4sntP/src'
D=B/'h3-restored-v4'
P=B/'h3-recovery-tools/lean-4.33.1-linux'
A=Path('/tmp/h3-third-wing-a17-first-9Ijcm2')
A2=Path('/tmp/h3-third-wing-a17-second-B7e9oL')
artifactDirs=[S.parent/'obj']+[B/x for x in ['h3-complex-instance-native/obj','h3-spine-2247/obj','h3-shared-spine-arithmetic/obj','h3-centered-width-recovery/reduced-rank-budget-I/obj']]+[Path('/tmp/centered-width-recovery/obj')]+[B/x for x in ['h3-centered-next25/obj','h3-centered-next42/obj','h3-centered-next74/obj','h3-g9-third-exact/obj','h3-sixone-eta-overlay/obj','h3-third-legacy-exact/wide-analytic-obj','h3-third-legacy-exact/archive-binary-obj','h3-third-legacy-exact/obj','h3-third-geometry-rehydrate/obj','h3-durable-restart/obj','h3-recovery-publish/ThirdGap','h3-g29-rehydrate/obj','h3-band-rehydrate/obj']]+[A2,A,D/'.lake/build/lib/lean',*sorted((D/'.lake/packages').glob('*/.lake/build/lib/lean')),P/'lib/lean']
sourceRoots=[W/'src',S,A2,A,B/'h3-sixone-eta-overlay/src',B/'h3-spine-2247',B/'h3-third-legacy-exact/src',B/'h3-third-legacy-exact/matching-pinned',B/'h3-recovery-publish/ThirdGap',D,D/'.lake/packages/mathlib',*sorted((D/'.lake/packages').glob('*')),P/'src/lean',P/'src/lean/lake']
@functools.lru_cache(None)
def digest(p):
 with p.open('rb') as f: return hashlib.file_digest(f,'sha256').digest()
aux={}
for f in itertools.chain(B.glob('h3-*/**/*.lean'),D.glob('Friedland/**/*.lean'),Path('/tmp/centered-width-recovery').glob('**/*.lean')):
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
stock='Mathlib.Analysis.Complex.Polynomial.Basic'
routes = sys.argv[1:] or ['Case3aComplexFtaMinimal0925','Case3aComplexFtaMinimum0925']
geom='Case3aLocalAbstract0848'
root='OfficialAfterThirdWingA17Second0925'
sx, sg, sr = [closure(m) for m in [stock,geom,root]]
for m,(s,u) in zip([stock,geom,root],[sx,sg,sr]):
 print(m,'total',len(s),'Mathlib',sum(k.startswith('Mathlib.') for k in s),'missing',len(u),','.join(sorted(u)[:15]))
def bytes_sum(kinds):
 size=collections.Counter();miss=set()
 for k in kinds:
  f=objFor(k)
  if f is None:miss.add(k);continue
  for kind,t in [('olean',f),('private',f.with_suffix('.olean.private')),('server',f.with_suffix('.olean.server')),('ir',f.with_suffix('.ir')),('irsig',f.with_suffix('.ir.sig'))]:
   if t.is_file():size[kind]+=t.stat().st_size
 return sum(size.values()),size,miss
def report(label, old, new, candidate):
 old_only=(old-new)-{stock}; new_only=(new-old)-{candidate}
 a,ac,mis_a=bytes_sum(old_only); b,bc,mis_b=bytes_sum(new_only)
 full_a,_,mis_fa=bytes_sum(old-new); full_b,_,mis_fb=bytes_sum(new-old)
 print(label,'excluding replaced leaves:',len(old_only),'removed /',len(new_only),'added /',len(old_only)-len(new_only),'net drop;',round(a/2**20,3),'MiB removed /',round(b/2**20,3),'added /',round((a-b)/2**20,3),'net bytes drop')
 print(label,'including leaves:',len(old-new),'removed /',len(new-old),'added /',round((full_a-full_b)/2**20,3),'net MiB; missing objects:',','.join(sorted(mis_fa|mis_fb)))
for c in routes:
 sy=closure(c)
 s,u=sy
 print(c,'total',len(s),'Mathlib',sum(k.startswith('Mathlib.') for k in s),'missing',len(u),','.join(sorted(u)[:15]))
 x,g,r=sx[0],sg[0],sr[0]
 report('isolated',x,s,c)
 report('local geometry',x|g,s|g,c)
 report('latest official union',x|g|r,s|g|r,c)
