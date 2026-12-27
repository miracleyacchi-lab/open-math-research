from pathlib import Path as P
import os,sys,re,time,fcntl,signal,subprocess as S,hashlib,tarfile,io
p=P(__file__).resolve().parent;r=p.parent;b=r/'restored-h3-1227';sha=lambda v:hashlib.sha256(v).hexdigest()
tag='F9D6E041';source=p/('actual-adopted-official-after-u5-then-u2-'+tag)
m='ActualH3AfterTheTwoPhysicalNativeSecondBankExclusionsOnEverySecondScopeOnAdoptedF9D6E041Dec27'
par='OfficialH3WithBothTrueFifthArmsFiniteBelow500AndUpperBelow400Beyond25Over8AndAllOtherLivePortsDec27'
stock='U2EveryOriginalSecondOrdinaryAndAllUnboundedHighPivotPortAtEveryTrueScopeRetainsAllItsInitialGuardsOutsideTheWholeActualAnyOwnerBank89Dec27'
pinned='f9d6e0410d4f426f9443e1c835fc65f78f93f21b1e66cdca5c9323c56cdcfc92';stSha='8f7cd56fc47f9c6464e8fa585730d84ddd50250a2be161193e7a56ecd2db354b'
srcSha='94c0f2e74f1bad261ba4e3d87c2509e118cff059c2baa0a3801e919be64edffb'
mode=sys.argv[1];assert mode in ['warm','cold','pack-warm','pack-cold']
assert source.is_dir(),'Wait for ACTUAL parent adoption; never start on provisional parent'
parents=(source/'selected-parent-path.txt').read_text().strip();dirs=[P(q)for q in parents.split(':')]
assert sha(next(q/(par+'.olean') for q in dirs if (q/(par+'.olean')).is_file()).read_bytes())==pinned
warm=p/'official-on-adopted-U5-f9d6e041-true-U2-warm'; cold=p/'official-on-adopted-U5-f9d6e041-true-U2-remotecold'; gsrc=p/'cold-second-all-original-scope-bridge'
for stage in ('strict','audit','K'):
 rec=gsrc/(stage+'.time');assert rec.is_file() and rec.read_text().strip().endswith('exit=0'),('wait for own actual parent warm/cold',stage)
assert sha((gsrc/(stock+'.olean')).read_bytes())==stSha and sha((source/(m+'.lean')).read_bytes())==srcSha
def put(f,val):
 if f.exists():assert f.read_bytes()==val,f
 else:f.write_bytes(val)
def ckAudit(content,mod):
 assert mod in content and not re.search('sorryAx|ofReduceBool|nativeDecide|unknown',content),mod
 axs=re.findall(r'depends on axioms:\s*\[([^\]]+)\]',content,re.S);assert axs,mod
 for x in axs:assert set(v.strip() for v in x.split(','))<={'propext','Classical.choice','Quot.sound'}
file=lambda w:'H3-Official-After-Both-Fifth-Finite-And-Entire-Third-Finite-On-F9D6E041-With-Both-Second-Original-Port-Bank-Exclusions-'+w+'-Dec27.tar.xz'
if mode.startswith('pack-'):
 kind=mode[5:];members={}
 for ext in ('.lean','.audit.lean','.olean'):members['delta/'+m+ext]=(warm/(m+ext)).read_bytes();members['delta/'+stock+ext]=(gsrc/(stock+ext)).read_bytes()
 for nd in ['unmodified-others-exact-difference.txt','parent-source.sha256','original-parent-source.lean.txt']:members['parent/'+nd]=(source/nd).read_bytes()
 for nm in ('replay-both-u2-anybank-ifs-on-exactly-two-rows-of-whichever-physically-adopted-parent.py',P(__file__).name):members['scripts/'+nm]=(p/nm).read_bytes()
 for label,d in [('stock-cold',gsrc),('official-warm',warm)]+([('official-remote-regenerated',cold)] if kind=='cold' else []):
  for k in ('strict','audit','K'):
   for ext in ('time','log'):members[label+'/'+k+'.'+ext]=(d/(k+'.'+ext)).read_bytes()
   assert members[label+'/'+k+'.time'].decode().strip().endswith('exit=0')
   if k=='audit':ckAudit(members[label+'/audit.log'].decode(),'u2_on_every_' if label=='stock-cold' else 'h3exact_iff_')
 members['parent/physical-raw-required.tsv']=(par+'\t'+pinned+'\n'+stock+'\t'+stSha+'\n').encode()
 members['get-locations-and-recovery.ja.txt']=('第2葉2欄の全Scope真bank非hit同値: 元受理原本Library file_00000000dbc092a79fc49e466036b2ac、SHA68172b7663b5b128015ced42ca18819fe72ca8a40a9cd4d0ce64ee5d1afdd3a2。Git f3fa15b817c4c5abfa0bd9e3f185936955c7c0dd の Dec27-U2-All-Scope-Actual-Ordinary-And-Unbounded-Owner-Fees-And-Marked-Four。公式旧親f9d6e041は最新統合manifest照合。固定Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。SHA256SUMS確認後、旧親の物理pathより先にdeltaを置き、元公式source/stockの通常strict・明示型・公理・leancheckerを復元。これは既親利用の差分コールド復元であり、全offline総展開と異なる。九入力1/9。').encode()
 members['SHA256SUMS']=''.join(sha(v)+'  '+x+'\n'for x,v in sorted(members.items())).encode()
 f=p/file(kind)
 if not f.exists():
  tf=f.with_suffix('.building')
  with tarfile.open(tf,'w:xz')as t:
   for nm,v in sorted(members.items()):
    ti=tarfile.TarInfo(nm);ti.size=len(v);t.addfile(ti,io.BytesIO(v))
  os.rename(tf,f)
 with tarfile.open(f)as t:assert all(t.extractfile(k).read()==v for k,v in members.items()) and set(t.getnames())==set(members)
 print(f.name,len(f.read_bytes()),len(members),sha(f.read_bytes()),flush=True);sys.exit(0)
d=warm if mode=='warm' else cold;d.mkdir(exist_ok=True)
if mode=='warm':
 for ext in ('.lean','.audit.lean'):put(d/(m+ext),(source/(m+ext)).read_bytes())
 envpath=str(d)+':'+str(gsrc)+':'+parents
else:
 f=P(sys.argv[2]).resolve();assert f.name==file('warm') and 'remote-cold' in str(f) and sha(f.read_bytes())==sha((p/f.name).read_bytes())
 with tarfile.open(f)as tf:
  for ln in tf.extractfile('SHA256SUMS').read().decode().splitlines():
   h,n=ln.split('  ',1);assert h==sha(tf.extractfile(n).read()),n
  for ext in ('.lean','.audit.lean'):put(d/(m+ext),tf.extractfile('delta/'+m+ext).read())
  put(d/(stock+'.olean'),tf.extractfile('delta/'+stock+'.olean').read())
  warmsha=sha(tf.extractfile('delta/'+m+'.olean').read())
 assert sha((d/(m+'.lean')).read_bytes())==srcSha and sha((d/(stock+'.olean')).read_bytes())==stSha
 envpath=str(d)+':'+parents
env={**os.environ,'PATH':str(b/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH'],'LEAN_PATH':envpath}
for k,cmd in [('strict',['lean','-j1','-M6000','-DwarningAsError=true','-o',m+'.olean',m+'.lean']),('audit',['lean','-j1','-M6000','-DwarningAsError=true',m+'.audit.lean']),('K',['leanchecker','-v',m])]:
 rec=d/(k+'.time');out=d/(k+'.log')
 if rec.exists():assert rec.read_text().endswith('exit=0'),rec;continue
 with (b/'lean.lock').open('a') as lock:
  signal.signal(signal.SIGALRM,lambda *_:sys.exit(75));signal.alarm(1400)
  while True:
   fcntl.flock(lock.fileno(),fcntl.LOCK_EX)
   if int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text())[1])>=7500000:break
   fcntl.flock(lock.fileno(),fcntl.LOCK_UN);time.sleep(2)
  signal.alarm(0);start=time.monotonic();res=S.run(['timeout','125',*cmd],cwd=d,env=env,stdout=out.open('w'),stderr=S.STDOUT);rec.write_text(f'wall={time.monotonic()-start:.3f} exit={res.returncode}');print(k,rec.read_text(),flush=True)
  if res.returncode:print(out.read_text()[-2000:]);sys.exit(res.returncode)
 if k=='audit':ckAudit(out.read_text(),'h3exact_iff_')
 if mode=='cold' and k=='strict':assert sha((d/(m+'.olean')).read_bytes())==warmsha,'cold reproduction mismatch'
put(d/'verified-physical.path',(envpath+'\n').encode());print('object',sha((d/(m+'.olean')).read_bytes()),flush=True)
