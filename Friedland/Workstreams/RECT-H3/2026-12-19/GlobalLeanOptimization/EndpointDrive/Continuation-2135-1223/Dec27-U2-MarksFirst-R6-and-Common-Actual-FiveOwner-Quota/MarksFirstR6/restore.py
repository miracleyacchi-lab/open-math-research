import sys,hashlib,subprocess,os
from pathlib import Path as P
p=P(__file__).resolve().parent
for line in (p/'SHA256SUMS').read_text().splitlines():
 h,n=line.split('  ',1);assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
bin,st=sys.argv[1:];e={**os.environ,'PATH':bin+':'+os.environ['PATH'],'LEAN_PATH':str(p/'delta')+':'+str(p/'parents')+':'+st};assert '4.33.1' in subprocess.check_output([bin+'/lean','--version'],text=True)
m='U2TrueThirteenFourteenRankBoundForASenderChosenAfterTheOriginalFreeMarksDec27R6'
for cmd in [['lean','-j1','-M3350','-DwarningAsError=true',m+'.audit.lean'],['leanchecker','-v',m]]:subprocess.run(cmd,cwd=p/'delta',env=e,check=True)
