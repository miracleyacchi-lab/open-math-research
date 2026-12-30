from pathlib import Path, PurePosixPath
import csv,io,json,zipfile,tarfile,hashlib,subprocess,sys,threading,os,re
ROOT=Path(os.environ.get('H3_RESTORE_WORKSPACE',str(Path(__file__).resolve().parents[2]))).resolve()
# Single persistent extraction/writer lock shared by independent scanner lanes.
import fcntl,shutil
_lock=(ROOT/'h3-dot-materialize.lock').open('a+');fcntl.flock(_lock.fileno(),fcntl.LOCK_EX)
_free=shutil.disk_usage(ROOT).free
if _free<2*(1024**3):print('WARNING disk free below 2GiB',_free,flush=True)
if _free<3*(1024**3)//2:raise SystemExit('STOP disk free below 1.5GiB before extraction')
_predict=int(os.environ.get('H3_PREDICT_BYTES','0'))
if _predict<0:raise ValueError('negative H3_PREDICT_BYTES')
if _free-_predict<3*(1024**3)//2:raise SystemExit('STOP predicted post-batch disk below 1.5GiB before extraction')
BASE=ROOT/'h3-dot-base-recovery/base'; V=BASE/'v'; LI=ROOT/'h3-dot-base-recovery/library-inputs'; PARENT=ROOT/'h3-dot-base-recovery/parent-inputs'
IDX=ROOT/'h3-dot-integration-candidates/archive-index'
if not IDX.is_dir():IDX=ROOT/'h3-dot-base-recovery/restore-custody/archive-index'
proofzip=LI/'H3_Proofs65.zip'
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def parse_manifest(data):
 out={}
 for line in data.decode().splitlines():
  if not line.strip():continue
  h,n=line.split('  ',1);out[n.removeprefix('./')]=h
 return out
with zipfile.ZipFile(proofzip) as z:
 routes_raw=z.read('routes65.tsv')
 routes={r['module']:r for r in csv.DictReader(io.StringIO(routes_raw.decode()),delimiter='\t')}
 proofs_manifest=parse_manifest(z.read('SHA256-Proofs65'))
 inside_manifest=parse_manifest(z.read('inside65.sha256'))
registry={r['name']:r for r in csv.DictReader((BASE/'arch/old/registry.tsv').open(),delimiter='\t')}
cache_manifest=parse_manifest((BASE/'prev/objects.sha256').read_bytes())
now_manifest=parse_manifest((BASE/'now/objects.sha256').read_bytes())
fc_manifest=parse_manifest((BASE/'fc/objects979.sha256').read_bytes())
roots=[BASE/'old',BASE/'old/parent',BASE/'old/math',BASE/'cache/objects',BASE/'old/extra',BASE/'arch/u2',BASE/'scope/bin',BASE/'prev/oldlink',V/'check65/local-objects',BASE/'now/selected-objects',BASE/'fc/selected-objects']
def write_bytes(dest,data,expected,size=None):
 h=hashlib.sha256(data).hexdigest()
 if h!=expected or (size is not None and len(data)!=size):raise ValueError(('bytes',str(dest),len(data),h,expected,size))
 dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists():
  if sha(dest)!=expected:raise ValueError(('existing-mismatch',str(dest)))
  return
 with dest.open('xb') as f:f.write(data)
def link(dest,src,expected):
 dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists():
  if sha(dest)!=expected: raise ValueError(('existing link differs',str(dest),str(src)))
  return
 dest.symlink_to(os.path.relpath(src,dest.parent))
def resolve(name):
 rel=Path(*name.split('.')).with_suffix('.olean')
 return next((p/rel for p in roots if (p/rel).is_file()),None)
def obtain_file_zipped(zip_path,name,dst,expected,size=None):
 with zipfile.ZipFile(zip_path) as z: data=z.read(name)
 write_bytes(dst,data,expected,size)
def fetch_tar(archive, tasks, zipmember=None):
 # tasks dict exact archive member -> list of (module,dest,sha,size)
 if not tasks:return
 if zipmember:
  z=zipfile.ZipFile(archive);f=z.open(zipmember)
  proc=subprocess.Popen(['zstd','-T1','-dc'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
  def pump():
   try:
    while True:
     b=f.read(1024*1024)
     if not b:break
     proc.stdin.write(b)
   except BrokenPipeError:pass
   finally:
    proc.stdin.close();f.close();z.close()
  th=threading.Thread(target=pump);th.start()
 else: proc=subprocess.Popen(['zstd','-T1','-dc',str(archive)],stdout=subprocess.PIPE)
 found=set()
 with tarfile.open(fileobj=proc.stdout,mode='r|',bufsize=1024*1024) as t:
  for mem in t:
   n=mem.name.removeprefix('./')
   if n not in tasks:continue
   if not mem.isfile():raise ValueError(('nonregular',n))
   data=t.extractfile(mem).read()
   for mod,dest,exp,size in tasks[n]:
    write_bytes(dest,data,exp,size)
    print('extract',mod,archive.name,n,len(data),flush=True)
   found.add(n)
 while proc.stdout.read(1024*1024):pass
 if zipmember:th.join()
 assert proc.wait()==0
 if found!=set(tasks):raise ValueError(('missing archive members',archive.name,set(tasks)-found))
def fetch_xz_zip(archive, member, tasks):
 found=set()
 with zipfile.ZipFile(archive) as z, z.open(member) as f, tarfile.open(fileobj=f,mode='r|xz',bufsize=1024*1024) as t:
  for mem in t:
   n=mem.name.removeprefix('./')
   if n not in tasks:continue
   if not mem.isfile():raise ValueError(('nonregular',n))
   data=t.extractfile(mem).read()
   for mod,dest,exp,size in tasks[n]:
    write_bytes(dest,data,exp,size);print('extract',mod,archive.name+':'+member,n,len(data),flush=True)
   found.add(n)
 if found!=set(tasks):raise ValueError(('missing xz members',archive.name,set(tasks)-found))
def ensure_route_manifest():
 p=V/'routes65.tsv'; expected=proofs_manifest['routes65.tsv']
 write_bytes(p,routes_raw,expected)
def get_common_index():
 idx={}
 for f in IDX.glob('*.members.tsv'):
  for line in f.read_text().splitlines():
   cols=line.split(maxsplit=5)
   if len(cols)!=6:continue
   name=cols[5].removeprefix('./')
   idx.setdefault(name,[]).append(f.name.removesuffix('.members.tsv'))
 return idx
def materialize(modules):
 ensure_route_manifest()
 idx=get_common_index()
 jobs={} # (archive, zipmember)
 xz_jobs={}
 post=[]
 unresolved=[]
 def task(a,mem,mod,dest,exp,size=None,zm=None):
  jobs.setdefault((a,zm),{}).setdefault(mem,[]).append((mod,dest,exp,size))
 u1=LI/'H3_U1_Handoff.zip'; range117=LI/'H3_Range117_Lean.zip'; g65=LI/'H3_Grid10_65.zip'; runtime65=LI/'H3_RuntimePatch65.zip'
 with zipfile.ZipFile(u1) as z:
  u1old=parse_manifest(z.read('OLD-FILES.sha256'));u1outer=parse_manifest(z.read('SHA256SUMS'))
  data=z.read('H3_U1_Closed133.zip');assert hashlib.sha256(data).hexdigest()==u1outer['H3_U1_Closed133.zip']
 u1nested=zipfile.ZipFile(io.BytesIO(data));u1new=parse_manifest(u1nested.read('SHA256SUMS'))
 with zipfile.ZipFile(range117) as z:range_manifest=parse_manifest(z.read('SHA256SUMS'))
 with zipfile.ZipFile(g65) as z:g65manifest=parse_manifest(z.read('InsideG65.sha256'))
 with zipfile.ZipFile(runtime65) as z:runtime65manifest=parse_manifest(z.read('SHA256-runtime-inside'))
 joined65=LI/'H3_Joined65.zip'
 with zipfile.ZipFile(joined65) as z:joined65manifest=parse_manifest(z.read('SHA256-Joined65'))
 standalone=LI/'StandaloneGridFirst49G.zip'
 with zipfile.ZipFile(standalone) as z:standalone_manifest=parse_manifest(z.read('SHA256SUMS'))
 def extra(loc,mod,src,sh,sz):
  # Explicit historical route-prefix mappings, always constrained by pinned hash.
  if joined65manifest.get(loc)==sh:
   obtain_file_zipped(joined65,loc,src,sh,sz);print('extract',mod,joined65.name,loc,sz,flush=True);return True
  if loc.startswith('G49/'):
   n=loc.removeprefix('G49/')
   if standalone_manifest.get(n)==sh:
    obtain_file_zipped(standalone,n,src,sh,sz);print('extract',mod,standalone.name,n,sz,flush=True);return True
  if loc in g65manifest and g65manifest[loc]==sh:
   task(g65,loc,mod,src,sh,sz,'CheckedG65.tar.zst');return True
  if loc in runtime65manifest and runtime65manifest[loc]==sh:
   task(runtime65,loc,mod,src,sh,sz,'CompiledPatch65.tar.zst');return True
  if loc.startswith('h3pack/'):
   n=loc.removeprefix('h3pack/')
   if u1outer.get(n)==sh:
    obtain_file_zipped(u1,n,src,sh,sz);print('extract',mod,u1.name,n,sz,flush=True);return True
  if loc.startswith('restored133/'):
   n=loc.removeprefix('restored133/')
   if u1new.get(n)==sh:
    write_bytes(src,u1nested.read(n),sh,sz);print('extract',mod,u1.name+':H3_U1_Closed133.zip',n,sz,flush=True);return True
   if u1old.get(n)==sh:
    # A matching directly held exact SHA in Range117 avoids large decompression.
    options=[k for k,v in range_manifest.items() if v==sh and Path(k).name==Path(n).name]
    if len(options)==1:
     obtain_file_zipped(range117,options[0],src,sh,sz);print('extract',mod,range117.name,options[0],sz,flush=True);return True
    xz_jobs.setdefault((u1,'old-compiled.tar.xz'),{}).setdefault(n,[]).append((mod,src,sh,sz));return True
  # Equivalent checkout paths in exact manifest, no hash ambiguity accepted.
  options=[k for k,v in range_manifest.items() if v==sh and Path(k).name==Path(loc).name]
  if len(options)==1:
   obtain_file_zipped(range117,options[0],src,sh,sz);print('extract',mod,range117.name,options[0],sz,flush=True);return True
  return False
 for mod in sorted(set(modules)):
  existing=resolve(mod);route=routes.get(mod);reg=registry.get(mod)
  expected=(route or reg or {}).get('sha256')
  if existing:
   if expected and sha(existing)!=expected:raise ValueError(('existing canonical failed',mod,str(existing),expected,sha(existing)))
   continue
  if route:
   source,loc=route['source'],route['location'];name=mod+'.olean';sh=route['sha256'];size=int(route['bytes'])
   if source=='common': mem='H3Work/'+loc;dest=V/'recovered'/mem
   elif source=='pooled':mem='local63/'+loc;dest=V/'pool'/mem
   else:mem='pinned65/'+name;dest=V/mem
   if source in ('common','pooled'):
    options=idx.get(mem,[])
    if len(options)!=1:
     print('archive index ambiguity or missing',mod,mem,options,flush=True);unresolved.append(mod);continue
    task(LI/(options[0]+'.tar.zst'),mem,mod,dest,sh,size)
   else:
    obtain_file_zipped(proofzip,mem,dest,sh,size)
   post.append((V/'check65/local-objects'/name,dest,sh))
   post.append((BASE/'old/parent'/name,dest,sh))
   continue
  if mod+'.olean' in now_manifest:
   n=mod+'.olean';d=BASE/'now/selected-objects'/n;task(BASE/'now/objects1011.tar.zst',n,mod,d,now_manifest[n]);continue
  if mod+'.olean' in fc_manifest:
   n=mod+'.olean';d=BASE/'fc/selected-objects'/n;task(BASE/'fc/objects979.tar.zst',n,mod,d,fc_manifest[n]);continue
  if mod=='Joined992':
   n='Joined992.olean';d=BASE/'old'/n;exp=(BASE/'arch/Joined992.sha256').read_text().split()[0]
   data=subprocess.check_output(['zstd','-T1','-dc',str(BASE/'arch/Joined992.olean.zst')]);write_bytes(d,data,exp);print('extract',mod,len(data),exp,flush=True);continue
  if reg:
   n=mod+'.olean';loc=reg['path'];fam=reg['family'];sh=reg['sha256'];sz=int(reg['bytes'])
   if fam=='previous':src=BASE/'prev'/loc
   elif fam=='delta':src=BASE/'arch/old'/loc
   elif fam=='cache':
    src=BASE/'cache/objects'/loc;task(PARENT/'H3_U4_Objects950.tar.zst','objects/'+loc,mod,src,sh,sz)
   elif fam=='env':
    src=V/loc
    if loc in inside_manifest:task(proofzip,loc,mod,src,sh,sz,'LeanProofs65.tar.zst')
    elif not src.exists() and not extra(loc,mod,src,sh,sz):
     print('unresolved env extra',mod,loc,flush=True);unresolved.append(mod);continue
   else:raise ValueError(reg)
   post.append((BASE/'old/parent'/n,src,sh));continue
  n='objects/'+mod+'.olean'
  if n in cache_manifest:
   dest=BASE/'cache'/n;task(PARENT/'H3_U4_Objects950.tar.zst',n,mod,dest,cache_manifest[n]);continue
  print('unresolved no indexed route',mod,flush=True);unresolved.append(mod)
 for (a,zm),ts in jobs.items():fetch_tar(a,ts,zm)
 for (a,zm),ts in xz_jobs.items():fetch_xz_zip(a,zm,ts)
 for dest,src,exp in post:
  if sha(src)!=exp:raise ValueError(('post hash',src))
  link(dest,src,exp)
 # exact helper sidecars (small, mandatory for modular loader)
 helper='H3ConjHelperSlim2135'
 need={}
 for suff in ['.olean','.olean.server','.olean.private','.ir','.ir.sig']:
  n='check65/'+helper+suff
  if n in inside_manifest:
   dst=V/n
   if not dst.exists():need[n]=[(helper+suff,dst,inside_manifest[n],None)]
   else:assert sha(dst)==inside_manifest[n]
 if need:fetch_tar(proofzip,need,'LeanProofs65.tar.zst')
 for suff in ['.olean','.olean.server','.olean.private','.ir','.ir.sig']:
  n='check65/'+helper+suff
  if n in inside_manifest:link(BASE/'old/parent'/(helper+suff),V/n,inside_manifest[n])
 return unresolved
mods=sys.argv[1:]
if not mods:
 mods=json.load(open(ROOT/'h3-dot-integration-candidates/actual-project-import-closure.json'))['unknown_project']
print('REQUEST',len(mods),mods,flush=True)
u=materialize(mods)
print('UNRESOLVED',len(u),u,flush=True)
