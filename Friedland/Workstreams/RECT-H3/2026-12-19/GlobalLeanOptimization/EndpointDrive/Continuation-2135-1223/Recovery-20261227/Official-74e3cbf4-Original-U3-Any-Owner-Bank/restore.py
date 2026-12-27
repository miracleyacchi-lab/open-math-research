from pathlib import Path
import os,sys,subprocess,hashlib
d=Path(__file__).resolve().parent;os.chdir(d);sha=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
for l in(d/'SHA256SUMS').read_text().splitlines():
 h,n=l.split('  ',1);assert sha(d/n)==h,n
ps=[Path(q)for q in os.environ['H3_PINNED_PATH'].split(':')]
for l in(d/'parent-pins.tsv').read_text().splitlines():
 n,h=l.split('\t');assert any((q:=x/(n+'.olean')).is_file() and sha(q)==h for x in ps),n
r=':'.join(map(str,[d]+ps));e={**os.environ,'LEAN_PATH':r,'LEAN_KERNEL_PATH':r};m='ActualH3AfterU1U2U4AndTheGenuineAnyOwnerQuotaBankOnTheEntireThirdDec27';h=sha(d/(m+'.olean'))
def run(*a):subprocess.run(a,env=e,check=True)
run(sys.executable,'generate-source.py','prior/ActualU1U2AndWholeOriginalFourthSixMarkExactDec27.lean','new-source')
assert (d/'new-source'/(m+'.lean')).read_bytes()==(d/(m+'.lean')).read_bytes()
assert (d/'new-source/AuditOfficial.lean').read_bytes()==(d/'AuditOfficial.lean').read_bytes()
if '--regenerate' in sys.argv:
 run('lean','-j1','-M5450','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
 assert sha(d/(m+'.olean'))==h
run('lean','-j1','-M5450','-DwarningAsError=true','AuditOfficial.lean');run('leanchecker','-v',m);print('EXACT ROOT',m,h,flush=True)
