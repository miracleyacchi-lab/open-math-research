from pathlib import Path as P
import sys,os,hashlib,subprocess as S
p=P(__file__).resolve().parent
for row in (p/"SHA256SUMS").read_text().splitlines():
 h,k=row.split("  ",1);assert hashlib.sha256((p/k).read_bytes()).hexdigest()==h,k
b,lp=sys.argv[1:];assert "4.33.1" in S.check_output([b+"/lean","--version"],text=True)
env={**os.environ,"PATH":b+":"+os.environ["PATH"],"LEAN_PATH":str(p/"delta")+":"+lp}
for m in ['U2TheThirteenActualMarkedOwnerClippedV24BankSuppliesTheEntireNativeGridAtFourteenByThreeHundredNineteenDec27OnTheFullyUnfoldedOriginalChecksR3']:
 for cmd in [["lean","-M6000","-j1","-DwarningAsError=true",m+".audit.lean"],["leanchecker","-v",m]]:S.run(cmd,cwd=p/"delta",env=env,check=True)
