from pathlib import Path as P
import hashlib,os,sys,subprocess as s
p=P(__file__).resolve().parent
for line in (p/'SHA256SUMS').read_text().splitlines():
 h,n=line.split('  ',1);assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
b,real=sys.argv[1:];assert '4.33.1' in s.check_output([b+'/lean','--version'],text=True)
env={**os.environ,'PATH':b+':'+os.environ['PATH'],'LEAN_PATH':str(p/'delta')+':'+str(p/'bank-parent')+':'+real};m='U2U4FiveOwnerBalancedQuotaUpToHeightSevenFromOnlyTheOriginalNaturalBudgetsDec27'
for cmd in [['lean','-M6000','-j1','-DwarningAsError=true',m+'.audit.lean'],['leanchecker','-v',m]]:s.run(cmd,cwd=p/'delta',env=env,check=True)
