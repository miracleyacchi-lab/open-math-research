"""Strict/exact/independent-K for just a single native slot. Requires a real
audited remote-tail cold receipt and the caller's currently adopted root
physical path/pin. Outputs a small external custody candidate, not an adoption.
Mode 'cold' takes source/expected .olean from a re-materialized archive.
Original donor stages/shared standard parent remain in per-stage cold dirs.
"""
from pathlib import Path
import sys,os,time,fcntl,hashlib,subprocess,json,tarfile,io
d=Path(__file__).resolve().parent;r=d.parents[1];base=r/'restored-h3-1227';tool=base/'toolchain/lean-4.33.1-linux/bin'
mode,pin,pathfile,target=sys.argv[1:5];p=Path(target).resolve();c=d/'independent-remote-nine-stage-cold';state=json.loads((d/'cold-terminal-ready.json').read_text());sha=lambda z:hashlib.sha256(z.read_bytes()).hexdigest()
port,=c.glob('U3TheEntireOriginalThird*.olean');assert sha(port)==state['object'];dirmode=p/'strict' if mode=='warm' else p/'cold';dirmode.mkdir(exist_ok=True,parents=True)
parentPath=Path(pathfile).read_text().strip();terms=[Path(x) for x in parentPath.split(':') if x];pf=next((z/(pname+'.olean')for z in terms for pname in [json.loads((p/'parent-replacement-receipt.json').read_text())['parent']]if (z/(pname+'.olean')).is_file()),None);assert pf and sha(pf)==pin
pins=json.loads((p/'parent-replacement-receipt.json').read_text());assert pins['parent_object']==pin;mod=pins['module']
if mode=='warm':
 for name in [mod+'.lean','Audit.lean']:(dirmode/name).write_bytes((p/name).read_bytes())
else:
 remote=Path(sys.argv[5]).resolve();remoteSHA=sys.argv[6];assert sha(remote)==remoteSHA
 with tarfile.open(remote) as t:
  for h,n in (l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()):assert hashlib.sha256(t.extractfile(n).read()).hexdigest()==h
  assert json.loads(t.extractfile('parent-replacement-receipt.json').read())==pins
  for name in [mod+'.lean','Audit.lean']:(dirmode/name).write_bytes(t.extractfile(name).read())
  expect=hashlib.sha256(t.extractfile(mod+'.olean').read()).hexdigest()
extra=r/'h3-recovery-1227/u5-port-join/library-562-readback/separate'
lp=str(dirmode)+':'+str(c)+':'+(c/'isolated-physical-path-prefix.txt').read_text().strip()+':'+str(extra)+':'+parentPath
assert '/whole-tall-37/stages/' not in lp
E={**os.environ,'PATH':str(tool)+':'+os.environ['PATH'],'LEAN_PATH':lp,'LEAN_KERNEL_PATH':lp}
with (base/'lean.lock').open('a') as lk:
 while True:
  fcntl.flock(lk,fcntl.LOCK_EX)
  if int(next(x.split()[1]for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))>=7500000:break
  fcntl.flock(lk,fcntl.LOCK_UN);time.sleep(3)
 for tag,cmd in [('ordinary-strict',[str(tool/'lean'),'-j1','-M5550','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean']),('exact-and-axioms',[str(tool/'lean'),'-j1','-M5550','-DwarningAsError=true','Audit.lean']),('independent-K',[str(tool/'leanchecker'),'-v',mod])]:
  tf=dirmode/(tag+'.time');log=dirmode/(tag+'.log')
  if tf.is_file():
   v=json.loads(tf.read_text());assert v['exit']==0 and v['source']==sha(dirmode/(mod+'.lean'));continue
  now=time.monotonic()
  with log.open('w')as out:
   try:rv=subprocess.run(cmd,cwd=dirmode,env=E,stdout=out,stderr=subprocess.STDOUT,timeout=100).returncode
   except subprocess.TimeoutExpired:rv=124
  t={'exit':rv,'wall':round(time.monotonic()-now,3),'source':sha(dirmode/(mod+'.lean'))};tf.write_text(json.dumps(t)+'\n');print(tag,t,flush=True)
  if rv:print(log.read_text()[-800:]);sys.exit(rv)
  if tag=='ordinary-strict' and mode=='cold':assert sha(dirmode/(mod+'.olean'))==expect
audit=(dirmode/'exact-and-axioms.log').read_text();assert len(audit.split('depends on axioms:'))==3
for t in audit.split('depends on axioms:')[1:]:assert {x.strip() for x in t.split('[',1)[1].split(']',1)[0].split(',')}<={'propext','Classical.choice','Quot.sound'}
assert 'replaying '+mod in (dirmode/'independent-K.log').read_text()
files={k.name:k.read_bytes()for k in dirmode.iterdir()if k.is_file()};files['parent-replacement-receipt.json']=(p/'parent-replacement-receipt.json').read_bytes()
for k in ['generate-one-actual-third-change-on-adopted-root.py','strict-one-slot-on-approved-current-root.py','cold-endpoint-from-checked-remote.py']:files[k]=(d/k).read_bytes()
files['verified-port.json']=(d/'cold-terminal-ready.json').read_bytes()
files['RESTORE.ja.txt']=('元の全物理親のうち最新公式親'+pin+'を確認し、遠隔9段の最強第三1213型の別dir再生後、同梱生成器で同一原親sourceを指定して検証する。公式根が更新済みなら巻き戻さず、新親の第三一欄だけの差分を再生成。V24固定、Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。全称第三そのものや全H3の閉鎖とは別。').encode()
files['SHA256SUMS']=''.join(hashlib.sha256(v).hexdigest()+'  '+k+'\n' for k,v in sorted(files.items())).encode()
name='H3-Original-Official-One-Third-Tail-Strong-1213-Three-Nonhits-On-'+pin[:8]+'-'+mode+'-Dec27.tar.xz';o=p/name
with tarfile.open(o,'w:xz',preset=5)as t:
 for k,v in sorted(files.items()):
  i=tarfile.TarInfo(k);i.size=len(v);t.addfile(i,io.BytesIO(v))
meta={'file':name,'members':len(files),'sha':sha(o),'bytes':o.stat().st_size,'object':sha(dirmode/(mod+'.olean')),'parent':pin}
(p/(mode+'-ready.json')).write_text(json.dumps(meta)+'\n');print(meta,flush=True)
