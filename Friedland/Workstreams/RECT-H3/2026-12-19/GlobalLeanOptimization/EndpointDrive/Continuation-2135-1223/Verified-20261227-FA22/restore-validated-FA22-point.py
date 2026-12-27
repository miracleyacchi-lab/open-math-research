"""Isolated restore of the authorized Proof38 canonical FA22 original pivot chain.
Use no unverified or mutable artifacts. Dependencies supplied explicitly:
 --raw <directory with both original exact FlatSweep.zip/P50.zip inputs>
 --ledger <JSON list of accepted per-delta {archive, sha256}> ; --deltas <directory of the remote readbacks>
 --out <new, empty path>. Optional --test with fixed BIN and LEAN_PATH for original H3 base only.
Does not mark completion if FASolved28 + exact audit are not present.
"""
from pathlib import Path
import hashlib,os,json,zipfile,tarfile,argparse,subprocess,fcntl,re
P=argparse.ArgumentParser();P.add_argument('--raw',type=Path,required=True);P.add_argument('--ledger',type=Path,required=True);P.add_argument('--deltas',type=Path,required=True);P.add_argument('--out',type=Path,required=True);P.add_argument('--test',action='store_true');args=P.parse_args()
H=lambda b:hashlib.sha256(b).hexdigest()
raw={'FA22_FlatSweep.zip':'4301777fe82d3fd5b4a9bc2d759e1577961e24a50356f3e6b2ec9a45b9dbf522','FA22_P50.zip':'1e5e2a75d0f380c70a1583f6a8c6647b9369ef0ed12d11eb11e247d3f73ab15b'}
out=args.out.resolve();out.mkdir(exist_ok=False,parents=True); pars=out/'raw';pars.mkdir(); ol=out/'objects';ol.mkdir();so=out/'sources';so.mkdir();auditlog={}
def safe_name(k):
 p=Path(k); return not p.is_absolute() and not ('..' in p.parts or '\\' in k or ':' in k)
def stage(f,v):
 assert f.parent.is_relative_to(out) and not f.is_symlink() and not f.parent.is_symlink()
 f.parent.mkdir(exist_ok=True,parents=True)
 if f.exists():assert f.read_bytes()==v,f
 else:f.write_bytes(v)
def archivehash(p,sz):
 h=hashlib.sha256()
 with p.open('rb')as f:
  while x:=f.read(1024*1024):h.update(x)
 assert h.hexdigest()==sz,(p,h.hexdigest())
for name,digest in raw.items():
 p=args.raw/name;archivehash(p,digest)
 with zipfile.ZipFile(p)as z:
  for n in z.namelist():
   assert safe_name(n);k=Path(n)
   if k.suffix not in ['.olean','.lean']:continue
   v=z.read(n);stage(pars/k,v)
 auditlog[name]=digest
entries=json.loads(args.ledger.read_text());assert isinstance(entries,list)
for it in entries:
 n=it.get('archive',it.get('file_name'));assert n==Path(n).name and n.startswith('H3-Actual-FA22-Validated-Exact-267-Point-') and bool(re.fullmatch('[0-9a-f]{64}',it['sha256']))
 p=args.deltas/n;archivehash(p,it['sha256'])
 with tarfile.open(p)as t:
  members=t.getmembers()
  assert len({m.name for m in members})==len(members)
  specs={l.split('  ',1)[1]:l.split('  ',1)[0]for l in t.extractfile('SHA256SUMS').read().decode().splitlines()}
  assert set(specs)=={m.name for m in members if m.name!='SHA256SUMS'}
  for m in members:
   assert m.isfile() and safe_name(m.name)
   if m.name=='SHA256SUMS':continue
   v=t.extractfile(m).read(); assert H(v)==specs[m.name]
   if m.name.startswith('objects/') and Path(m.name).suffix=='.olean':stage(ol/Path(m.name).name,v)
   elif m.name.startswith('source/') and Path(m.name).suffix=='.lean':stage(so/Path(m.name).name,v)
 auditlog[n]=it['sha256']
(out/'RESTORED_RAW_SHA256.json').write_text(json.dumps(auditlog,indent=2)+'\n')
if args.test:
 for k in ['FASolved28','AuditPinnedActualFA22GridDec27']:assert (ol/(k+'.olean')).exists() and (so/(k+'.lean')).exists(),k+' not restored'
 bins=Path(os.environ['H3_LEAN_BIN']);fixed=os.environ['H3_FIXED_BASE_PATH']
 paths=[ol]+list(dict.fromkeys(f.parent for f in pars.rglob('*.olean')))
 env=dict(os.environ,LEAN_PATH=':'.join(str(d)for d in paths)+':'+fixed,PATH=str(bins)+':'+os.environ['PATH'])
 with open(os.environ['H3_LEAN_LOCK'],'a+b')as lock,(out/'cold-verify.log').open('w')as log:
  fcntl.flock(lock.fileno(),fcntl.LOCK_EX); mem=[int(l.split()[1])for l in Path('/proc/meminfo').read_text().splitlines()if l.startswith('MemAvailable:')][0];assert mem>=7500000
  subprocess.run([bins/'lean','-j1','-M6100','-Ddebug.skipKernelTC=false','-DwarningAsError=true',str(so/'AuditPinnedActualFA22GridDec27.lean')],env=env,cwd=out,stdout=log,stderr=subprocess.STDOUT,check=True)
  for m in ['FASolved28','AuditPinnedActualFA22GridDec27']:subprocess.run([bins/'leanchecker','-v',m],cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
 print('isolated true Grid original: exact/audit/K passed; not full offline H3 environment')
else:print('selected delta hash/member readback only;',len(list(ol.glob('*.olean'))),'objects')
