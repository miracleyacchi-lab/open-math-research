"""Rehydrate a verified FA22 prefix in a fresh folder from authorized fixed artifacts.
Without --go this only restores and reports the exact next step, with NO Lean
recomputation. With --go run only missing checked modules, after confirming
no other FA22 job is active. For every new accepted stage preserve both logs.
This is not full-offline restoration of all H3 dependencies.
"""
from pathlib import Path as P
import argparse,hashlib,json,zipfile,tarfile,subprocess,re,os,time,fcntl
pa=argparse.ArgumentParser()
for x in ['proof38','raw','ledger','deltas','out']:pa.add_argument('--'+x,type=P,required=True)
pa.add_argument('--go',action='store_true');args=pa.parse_args();hh=lambda b:hashlib.sha256(b).hexdigest();hf=lambda p:hh(p.read_bytes())
raw=args.proof38;assert hf(raw)=='8de11e7fd3ded50492121d96164de72c2de3100ba4b9241ac64893e97518d805';helper=P(__file__).with_name('restore-point-selective.py');assert hf(helper)=='622c6593b82c5313c7f52511a7c89bd0749fab8046caa1abdfee54a64e57d694'
subprocess.run(['python3',str(helper),'--raw',str(args.raw),'--ledger',str(args.ledger),'--deltas',str(args.deltas),'--out',str(args.out)],check=True)
d=args.out.resolve();O=d/'objects';S=d/'sources';L=d/'checked-prefix';L.mkdir();M=d/'verified-records';M.mkdir()
notes={};order=None
for entry in json.loads(args.ledger.read_text()):
 n=entry.get('archive',entry.get('file_name'));p=args.deltas/n;assert hf(p)==entry['sha256']
 with tarfile.open(p)as t:
  doc=json.load(t.extractfile('bindings.json'));tord=json.load(t.extractfile('reproduce/exact-order.json'))
  if order is None:order=tord
  else:assert order==tord
  for s in doc['modules']:
   k=s['module'];assert k not in notes;notes[k]=s; assert hf(O/(k+'.olean'))==s['object']and hf(S/(k+'.lean'))==s['source']
   for x in ['strict.log','strict.time','kernel.log','kernel.time','accepted']:
    z=t.extractfile('logs/'+k+'.'+x).read()
    with (L/(k+'.'+x)).open('xb')as fp:fp.write(z)
   strict=(L/(k+'.strict.log')).read_text();ker=(L/(k+'.kernel.log')).read_text();a=(L/(k+'.accepted')).read_text()
   assert all(w not in strict+ker for w in ['sorryAx','error:','uncaught exception','PANIC'])
   assert s['source'] in a and s['object'] in a and 'replaying '+k in ker
   if re.fullmatch('FAStage[0-9]{2}',k):i=int(k[-2:]);assert 'Verified rows [%d, %d)'%(506*i,506*(i+1)) in strict
   with (M/(k+'.json')).open('x')as fp:json.dump(s,fp,indent=2)
assert order and order['archive_sha256']==hf(raw)
with zipfile.ZipFile(raw)as z:
 for n,h in order['sources'].items():
  ls=[k for k in z.namelist() if P(k).name==n+'.lean']
  blobs=[z.read(k)for k in ls];ok=[b for b in blobs if hh(b)==h];assert ok,n
  dest=S/(n+'.lean')
  if dest.exists():assert hf(dest)==h
  else:dest.write_bytes(ok[0])
final='AuditPinnedActualFA22GridDec27';audit='''import FASolved28
#check (H3FALinear.solved267 : RectangularH3.GridSpan 22 23 48 267)
#print axioms H3FALinear.solved267
#print axioms H3FALinear.allRows
'''
xy=S/(final+'.lean')
if not xy.exists():xy.write_text(audit)
assert xy.read_text()==audit
mods=['AuditPinnedFA22ParentsDec27','Fast267','FALinear28','FAElim28','FAShort28']+['FAStage%02d'%i for i in range(16)]+['FASolved28',final]
done=[m for m in mods if m in notes];assert set(done)==set(notes) and done==mods[:len(done)],'noncontiguous or foreign stage prefix, refused to infer closure'
res={'physically_restored_verified_modules':len(done),'already_checked_rows':sum(506 for m in done if m.startswith('FAStage')),'next_new_module':mods[len(done)] if len(done)<len(mods)else None,'original_final_accepted':final in notes,'does_not_claim_whole_FA_or_H3_offline':True}
(d/'NEXT.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res),flush=True)
if not args.go:raise SystemExit(0)
b=P(os.environ['H3_LEAN_BIN']);lk=P(os.environ['H3_LEAN_LOCK']);fixed=os.environ['H3_FIXED_BASE_PATH'];I=P(os.environ['H3_FA22_GLOBAL_JOB_LOCK'])
assert I.resolve()!=lk.resolve()
original=[q.parent for q in sorted((d/'raw').rglob('*.olean'))];paths=[O,*dict.fromkeys(original)];env=dict(os.environ,LEAN_PATH=':'.join(str(q)for q in paths)+':'+fixed,PATH=str(b)+':'+os.environ['PATH'])
with I.open('a+b')as inst:
 fcntl.flock(inst,fcntl.LOCK_EX|fcntl.LOCK_NB)
 for k in mods[len(done):]:
  out=O/(k+'.olean');src=S/(k+'.lean');assert not out.exists() and src.exists()
  with lk.open('ab')as l:
   fcntl.flock(l,fcntl.LOCK_EX)
   assert int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text()).group(1))>=7500000
   status={}
   for tag,cmd in [('strict',['lean','-j1','-M6100','-Ddebug.skipKernelTC=false','-DwarningAsError=true','-o',str(out),str(src)]),('kernel',['leanchecker','-v',k])]:
    t0=time.monotonic();a=subprocess.run(['timeout','1300',*cmd],cwd=S,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    with (L/(k+'.'+tag+'.log')).open('xb')as fp:fp.write(a.stdout)
    assert a.returncode==0 and out.is_file() and all(z not in a.stdout for z in [b'sorryAx',b'error:',b'PANIC',b'uncaught exception'])
    if tag=='kernel':assert ('replaying '+k).encode() in a.stdout
    if tag=='strict' and k.startswith('FAStage'):
     i=int(k[-2:]);assert ('Verified rows [%d, %d)'%(506*i,506*(i+1))).encode() in a.stdout
    status[tag]=dict(exit=a.returncode,seconds=round(time.monotonic()-t0,3),log_sha256=hh(a.stdout))
   status.update(module=k,source=hf(src),object=hf(out));(M/(k+'.json')).write_text(json.dumps(status,indent=2)+'\n');print('accepted just now',k,status['object'],flush=True)
  if k.startswith('FAStage'):time.sleep(25)
