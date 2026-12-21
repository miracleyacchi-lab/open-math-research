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

A=Path('/tmp/h3-case3a-d7-official-1104-MiZuhZ')
if A.is_dir():
 artifactDirs[0:0]=[Path(p) for p in (A/'ACTIVE-LEAN-PATH').read_text().strip().split(':')]+[A]
 sourceRoots[:0]=[A]
 for f in A.glob('**/*.lean'): aux.setdefault(f.stem,[]).append(f)
root='OfficialAfterA17FifthD9AndD71104'
high='Case3aValidMinimum0925'
old,m1=closure(root); h,m2=closure(high); old |= h
import csv
Q=B/'h3-publish-1226/Pending/High'
V=B/'h3-publish-1159/Verified'
names={r['new_module']:r['old_module'] for r in csv.DictReader((Q/'RELINK-INPUTS.tsv').open(),delimiter='\t')}
names.update({
'SharedSpineFixedPEigenbasisLight1159':'SharedSpineFixedPEigenbasis',
'SharedSpineSchubertEliminateLight1159':'SharedSpineSchubertEliminate',
'SharedSpineSchubertIncidenceLight1159':'SharedSpineSchubertIncidence',
'SharedSpineFixedPSpectrumLight1159':'SharedSpineFixedPSpectrum'})
oldSourceFor=sourceFor
def sourceFor(m):
 for loc in (Q,V/'High',V/'HighMonomial'):
  p=loc/(m+'.lean')
  if p.exists():return p
 return oldSourceFor(m)
c,miss=closure('OfficialHighAfterD7Relink1159')
c.remove('OfficialHighAfterD7Relink1159')
new={names.get(m,m) for m in c}
print('normalized old/new headers:',len(old),len(new))
print('missing source headers:', sorted(m1|m2|miss))
for label,combined in [('old-only',old-new),('new-only',new-old)]:
 print(label,len(combined))
 print(*sorted(combined),sep='\n')
print('light leaves in staged DAG:',sorted(m for m in c if m.endswith('Light1159')))
print('original leaf bypasses:', sorted(m for m in c if m in names.values()))
latest,_=closure(root)
supply,_=closure('Case3aValidMinimum0925Relink1159')
print('actual root-only headers',len(latest-supply),'actual supplier-only headers',len(supply-latest),'common',len(latest&supply))
for title,mods in [('supplier-only',supply-latest),('root-only',latest-supply)]:
 print('===',title)
 for m in sorted(mods): print(m)
sourceFor=functools.lru_cache(None)(sourceFor)
adj={m:headers(f) for m in latest|supply if (f:=sourceFor(m)) is not None}
for r,o,m,k in [(root,supply,'OfficialAfterThirdWingA17FifthD9Transferred1031','A17FifthLive1031'),('Case3aValidMinimum0925Relink1159',latest,'Case3aValidMinimum0925Relink1159','ThirdOfficialAfterRestored387Ends')]:
 seen=set(); todo=[r]
 while todo:
  v=todo.pop()
  if v in seen:continue
  seen.add(v)
  todo.extend(w for w in adj.get(v,()) if (v,w)!=(m,k))
 orig,_=closure(r)
 diff=(orig-seen)-o
 print('TARGET',m,k,len(diff),sum(p.stat().st_size for n in diff if (p:=objFor(n)) is not None),sorted(diff))
s='Case3aValidMinimum0925Relink1159'; g='SharedSpineNormalAffineGenuineSchubertRelink1159'
replacements={
'SharedSpineActualFirstQEntireRelink1159':['SharedSpineFirstAffineShear','SharedSpineAffineNormalReadback','SharedSpineFixedPEntireNormalRelink1159'],
'SharedSpineScalarOldColumnsSplitRelink1159':['Mathlib.Logic.Equiv.Fin.Basic'],
'SharedSpineActualOldEq3JointRelink1159':['SharedSpineFixedPEntireNormalRelink1159'],
'SharedSpineOriginalEq3DirectInputRelink1159':['SharedSpineNormalScalarCrossGuard','SharedSpineAffineNormalReadback']}
old=closure(s)[0]|latest
def walk(seed):
 seen=set(); todo=list(seed)
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n)
  a=adj.get(n)
  if a is None:
   f=sourceFor(n)
   a=headers(f) if f else set()
  todo.extend((a-{g})|set(replacements[n]) if n in replacements else a)
 return seen
new=walk([s,root]); diff=old-new
print('SHIM',len(diff),sum(p.stat().st_size for n in diff if (p:=objFor(n)) is not None),sorted(diff),'added', sorted(new-old))
