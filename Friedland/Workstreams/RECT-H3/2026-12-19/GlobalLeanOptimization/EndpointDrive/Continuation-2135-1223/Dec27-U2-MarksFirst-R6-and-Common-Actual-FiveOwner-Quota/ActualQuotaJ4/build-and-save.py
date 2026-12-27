from pathlib import Path as P
import subprocess as s,os,sys,hashlib,fcntl,signal,time,re,shutil,tarfile,io
p=P(__file__).resolve().parent;r=p.parent;b=r/'restored-h3-1227';d=p/'quota-slim-r2';l=p/'quota-slim-r2-logs';c=p/'cold-quota-on-physical-Bank89';c.mkdir(exist_ok=True);std=(b/'standard-lean-path.txt').read_text().strip();cp=(r/'h3-recovery-1227/recovered-root-physical.path').read_text().strip();bank=r/'u3-1227/cold-bank89';eleven=r/'u3-1227/cold-eleven89';sha=lambda x:hashlib.sha256(x).hexdigest();data={}; mods=['U2U4PureFiveOwnerSevenHeightNativeScalarQuotaCoreDec27','U2U4FiveOwnerBalancedQuotaUpToHeightSevenFromOnlyTheOriginalNaturalBudgetsDec27'];
for m in mods:
 for mo in ('strict','audit','K'):
  assert (l/(m+'.'+mo+'.time')).read_text().endswith('exit=0')
  for e in ['log','time']:
   f=l/(m+'.'+mo+'.'+e);data['warm/'+f.name]=f.read_bytes()
 for e in ['.lean','.olean','.audit.lean']:
  f=d/(m+e);shutil.copy2(f,c/f.name);data['delta/'+f.name]=f.read_bytes()
for x in ['U3U5TheSelectivelyReplayedOriginalV24BankPayloadAndUpperFiveOwnerGateDec27.olean','raw/Arithmetic89.lean','raw/Arithmetic89.olean','external-canonical.pins.tsv','README.ja.txt']:
 f=bank/x;assert f.is_file();data['bank-parent/'+x]=f.read_bytes()
env={**os.environ,'LEAN_PATH':':'.join([str(c),str(bank),str(eleven),cp]),'PATH':str(b/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH']};m=mods[-1]
for mo,cmd in [('audit',['lean','-M6000','-j1','-DwarningAsError=true',m+'.audit.lean']),('K',['leanchecker','-v',m])]:
 f=c/(mo+'.log');t=c/(mo+'.time')
 if not (t.is_file() and t.read_text().strip().endswith('exit=0')):
  with (b/'lean.lock').open('a') as lk:
   signal.signal(signal.SIGALRM,lambda *args:sys.exit(75));signal.alarm(1200)
   while True:
    fcntl.flock(lk,fcntl.LOCK_EX)
    if int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text())[1])>=7500000:break
    fcntl.flock(lk,fcntl.LOCK_UN);time.sleep(2)
   signal.alarm(0);start=time.monotonic();res=s.run(['timeout','115',*cmd],cwd=c,env=env,stdout=f.open('w'),stderr=s.STDOUT);t.write_text(f'wall={time.monotonic()-start:.3f} exit={res.returncode}');assert res.returncode==0,(t.read_text(),f.read_text()[-1200:])
 assert not re.search('sorryAx|Lean.ofReduceBool|nativeDecide',f.read_text());data['cold/'+f.name]=f.read_bytes();data['cold/'+t.name]=t.read_bytes();print(mo,t.read_text(),flush=True)
data['restore.py']=b'''from pathlib import Path as P\nimport hashlib,os,sys,subprocess as s\np=P(__file__).resolve().parent\nfor line in (p/'SHA256SUMS').read_text().splitlines():\n h,n=line.split('  ',1);assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h\nb,real=sys.argv[1:];assert '4.33.1' in s.check_output([b+'/lean','--version'],text=True)\nenv={**os.environ,'PATH':b+':'+os.environ['PATH'],'LEAN_PATH':str(p/'delta')+':'+str(p/'bank-parent')+':'+real};m='U2U4FiveOwnerBalancedQuotaUpToHeightSevenFromOnlyTheOriginalNaturalBudgetsDec27'\nfor cmd in [['lean','-M6000','-j1','-DwarningAsError=true',m+'.audit.lean'],['leanchecker','-v',m]]:s.run(cmd,cwd=p/'delta',env=env,check=True)\n''';data['checks.py']=(p/'check-quota-slim-r2.py').read_bytes();data['build-and-save.py']=P(__file__).read_bytes();data['notes.ja.txt']='固定Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。runtimeと標準ライブラリ、v395原parent closureおよびU3の元11-grid+Bank89原parentに依存。完全offline一括復元ではない。純Nat原定義は原Arithmetic89と同じ値、別名namespaceで再生。最終2定理はcanonical Feasibleの実importを使用。U2/U4全域閉鎖や新cutの主張ではない。'.encode();data['SHA256SUMS']=''.join(sha(v)+'  '+k+'\n' for k,v in sorted(data.items())).encode();target=p/'H3-U2-U4-True-Five-Owner-Quota-On-Original-Bank89-Two-K-Checked-Objects-And-Separate-Cold-Dec27.tar.xz';
if target.exists():print('verified final file already exists; no overwrite', target);sys.exit(0)
with tarfile.open(target,'x:xz') as t:
 for n,v in sorted(data.items()):
  i=tarfile.TarInfo(n);i.size=len(v);t.addfile(i,io.BytesIO(v))
print(target.name,target.stat().st_size,len(data),sha(target.read_bytes()))
