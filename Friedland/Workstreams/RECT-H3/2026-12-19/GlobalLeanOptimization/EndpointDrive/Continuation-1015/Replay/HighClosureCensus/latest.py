from pathlib import Path
import re,collections,itertools,sys,os,hashlib,functools
B=Path.cwd()
W=B/'h3-g9-third-exact'
S=B/'h3-case3a-0925.v4sntP/src'
D=B/'h3-restored-v4'
P=B/'h3-recovery-tools/lean-4.33.1-linux'
A=Path('/tmp/h3-third-wing-a17-first-9Ijcm2')
ODD=Path('/tmp/h3-case3a-odd-0959')
A3=Path('/tmp/h3-third-wing-a17-third-0959-loMS3H')
HIGHFD=B/'h3-case3a-direct-four-0959.9TCnsG'
LOW=Path('/tmp/h3-case3a-divisible-0925')
TWO=Path('/tmp/h3-case3a-two-0941')
HIGHI=Path('/tmp/h3-case3a-high-integer-0941-AleKb8')
COMB=Path('/tmp/h3-case3a-two-high-integer-0941-Fm55bL')
A2=Path('/tmp/h3-third-wing-a17-second-B7e9oL')
artifactDirs=[S.parent/'obj']+[B/x for x in ['h3-complex-instance-native/obj','h3-spine-2247/obj','h3-shared-spine-arithmetic/obj','h3-centered-width-recovery/reduced-rank-budget-I/obj']]+[Path('/tmp/centered-width-recovery/obj')]+[B/x for x in ['h3-centered-next25/obj','h3-centered-next42/obj','h3-centered-next74/obj','h3-g9-third-exact/obj','h3-sixone-eta-overlay/obj','h3-third-legacy-exact/wide-analytic-obj','h3-third-legacy-exact/archive-binary-obj','h3-third-legacy-exact/obj','h3-third-geometry-rehydrate/obj','h3-durable-restart/obj','h3-recovery-publish/ThirdGap','h3-g29-rehydrate/obj','h3-band-rehydrate/obj']]+[ODD/'obj',A3,HIGHFD/'obj',A2,A,LOW/'obj',TWO/'obj',HIGHI,COMB,D/'.lake/build/lib/lean',*sorted((D/'.lake/packages').glob('*/.lake/build/lib/lean')),P/'lib/lean']
sourceRoots=[W/'src',S,A3,ODD/'src',HIGHFD/'src',A2,A,LOW/'src',TWO/'src',HIGHI,COMB,B/'h3-sixone-eta-overlay/src',B/'h3-spine-2247',B/'h3-third-legacy-exact/src',B/'h3-third-legacy-exact/matching-pinned',B/'h3-recovery-publish/ThirdGap',D,D/'.lake/packages/mathlib',*sorted((D/'.lake/packages').glob('*')),P/'src/lean',P/'src/lean/lake']
@functools.lru_cache(None)
def digest(p):
 with p.open('rb') as f: return hashlib.file_digest(f,'sha256').digest()
aux={}
for f in itertools.chain(B.glob('h3-*/**/*.lean'),D.glob('Friedland/**/*.lean'),Path('/tmp/centered-width-recovery').glob('**/*.lean'),LOW.glob('**/*.lean'),TWO.glob('**/*.lean'),HIGHI.glob('**/*.lean'),COMB.glob('**/*.lean'),A3.glob('**/*.lean'),ODD.glob('**/*.lean')):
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

def fmt(mods):
 ss,mm=sizes(mods)
 return f"{len(mods)} modules {sum(ss.values())} bytes {round(sum(ss.values())/2**20,3)} MiB by kind {dict(sorted(ss.items()))}; missing objects {sorted(mm)}"
names=["OfficialHighAfterDirectFour0959","OfficialAfterThirdAllFour","OfficialAfterThirdWingA17Third0959","OfficialAfterA17ThirdAndCase3aTwoOdd1000","Case3aValidMinimum0925"]
d={}
for n in names:
 cc,h=closure(n); d[n]=cc
 print(n,"source",sourceFor(n),"pin",digest(objFor(n)).hex(),"total",fmt(cc),"missing sources",sorted(h))
hi,alf,a3,odd,valid=(d[n] for n in names)
anchor=hi|alf
for name,x in [('A17Third integer cut only',a3),('latest odd D2/A17Third',odd),('remove high Valid but keep latest',odd)]:
 base=anchor if not name.startswith('remove') else valid
 print(name,'plus relative to anchor',fmt(x-base))
 if not name.startswith('remove'):
  for m in sorted(x-base,key=lambda m:-sum(sizes({m})[0].values()))[:8]:
   print('plus',m,fmt({m}))
print('latest + Valid union',fmt(odd|valid))
print('latest + accepted HighDirect root (wrapper adds one)',fmt(odd|hi))
print('latest + Valid versus accepted HighDirect',fmt((odd|valid)-hi), 'drops from prior',fmt(hi-(odd|valid)))
print('latest + Valid versus AllFour+HighDirect',fmt((odd|valid)-anchor))
print('odd D2 versus A17Third marginal',fmt(odd-a3))
