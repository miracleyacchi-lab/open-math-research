from pathlib import Path
import csv,hashlib,tarfile,io,sys,subprocess,concurrent.futures,re,collections
R=Path('h3-recovery-1630'); O=R/'objects'; O.mkdir(exist_ok=True)
P='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/d1e45efc5e4aff5beaab23bdcc9b913345866571/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
A={}; byst={}
for f in sorted(R.glob('ACCEPTANCE-*.tsv')):
 st=f.stem.split('-')[-1]; byst[st]={}
 for a in csv.DictReader(f.open(),delimiter='\t'):
  if a.get('archive') and a.get('module') and a.get('object_sha256'):
   entry=(st,a); A.setdefault(a['module'],[]).append(entry);byst[st][a['module']]=a
paths=(R/'all-paths.txt').read_text().splitlines(); done=set(); seen=set(); missing=set(); fetched=set(); errors=[]

def get(url,p):
 if p.exists() and p.stat().st_size: return
 p.parent.mkdir(parents=True,exist_ok=True);tmp=p.with_name(p.name+'.tmp');subprocess.run(['curl','-fLsS','--retry','1','--max-time','120',url,'-o',str(tmp)],check=True);tmp.rename(p)
def archive(st,x):
 key=(st,x['archive']); dest=R/'F-archives'/st/Path(key[1]).name
 if dest.exists():return dest
 arc=key[1]; basename=Path(arc).name.removesuffix('.tar.gz'); prefix=f'Continuation-{st}-1223/'+arc.rsplit('/',1)[0]+'/'+basename
 manifest=R/'F-archives'/st/(basename+'.parts.sha256'); get(P+prefix+'.parts.sha256',manifest)
 parts=[]
 for ln in manifest.read_text().splitlines():
  h,p=ln.split(maxsplit=1); p=Path(p).name; parts.append((h,p))
 with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(lambda hp:get(P+f'Continuation-{st}-1223/'+arc.rsplit('/',1)[0]+'/'+hp[1],manifest.parent/hp[1]),parts))
 raw=b''
 for h,p in parts:
  b=(manifest.parent/p).read_bytes();assert hashlib.sha256(b).hexdigest()==h,(st,p);raw+=b
 dest.write_bytes(raw);print('ARCHIVE',st,arc,len(raw),flush=True);return dest

def loadarchive(st,x):
 k=(st,x['archive'])
 if k in fetched:return
 fetched.add(k);dest=archive(st,x)
 with tarfile.open(dest) as t:
  for f in t.getmembers():
   if not f.isfile():continue
   n=Path(f.name).name; mo=n.split('.')[0]; a=byst[st].get(mo)
   if not a:continue
   b=t.extractfile(f).read();s=hashlib.sha256(b).hexdigest()
   if n.endswith('.lean'): assert s==a['source_sha256'],(n,s,a['source_sha256'])
   if n.endswith('.olean'): assert s==a['object_sha256'],(n,s,a['object_sha256'])
   p=O/n
   if p.exists() and hashlib.sha256(p.read_bytes()).hexdigest()!=s:print('CONFLICT',n,flush=True);continue
   p.write_bytes(b)
q=collections.deque(sys.argv[1:])
while q:
 m=q.popleft()
 if m in seen or m.startswith(('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient')): continue
 seen.add(m)
 if not (O/(m+'.olean')).exists():
  # only select uniquely pinned object
  cs=A.get(m,[]); hs={a['object_sha256'] for _,a in cs}
  if len(hs)!=1: print('MISSING/AMBIGUOUS',m,len(cs),flush=True);missing.add(m);continue
  st,a=cs[-1];
  try:loadarchive(st,a)
  except Exception as e:print('ERROR',m,e,flush=True);errors.append(m);continue
 s=O/(m+'.lean')
 if not s.is_file() or not (O/(m+'.olean')).is_file():print('NO SOURCE/OBJ',m,flush=True);missing.add(m);continue
 done.add(m);q.extend(re.findall(r'^import\s+(\S+)',s.read_text(),re.M))
print('DONE',len(done),sorted(done));print('MISSING',sorted(missing));print('ERRORS',errors)
