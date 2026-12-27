from pathlib import Path as P
import sys,hashlib,tarfile,io,json
p=P(__file__).resolve().parent;selected=p/'selected';checks=p/'checks-27';u=P(sys.argv[1]).resolve();name='ActualU1CurrentAndAllU2IntegerPivotHighExactDec27';data={}
names=[name]+[next(selected.glob(k+'*.olean')).stem for k in ['U2EachActualHighNonpayResidualUnder','U2TrueOrdinaryIntegerRectanglesForEveryUnboundedPivotCount']]
src=(selected/(name+'.lean')).read_text();up=src.splitlines()[0].split()[1]
hs=lambda b:hashlib.sha256(b).hexdigest()
obj=selected/(name+'.olean');assert obj.is_file() and all('exit=0' in (checks/(name+'.'+t+'.time')).read_text() for t in ['strict','audit','K'])
for m in names:
 for x in ['.lean','.olean']+(['.audit.lean'] if m==name else []):
  data['delta/'+m+x]=(selected/(m+x)).read_bytes()
for t in ['strict','audit','K']:
 for ext in ['.log','.time']:data['warm/'+t+ext]=(checks/(name+'.'+t+ext)).read_bytes()
for f in [p/'rebase-onto-accepted-latest-U1-only.py',p/'check-candidate.py',P(__file__)]:data['generators/'+f.name]=f.read_bytes()
data['dependency-library-ledger.ja.txt']=('Lean4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; V24固定。基底・固定依存はremote統合manifest参照。元公式root75504b7c6452e59f01e98244d941d1766f9ffe5e93e7d10f7c1bd56a0c92d6c4。U1新rootの実archiveは親manifest登録済みの'+up+'、object SHA '+hs((u/(up+'.olean')).read_bytes())+'。全k原証明差分SHA98ffd1aa699ac25fd687adbe0560321189f2c0cd81c50394903082ca14cf8e38、14欄全k原証明差分SHA5312347838ff31f873836f9cf635cbc0e41d9bfee46029345522668223d5dfc3を同梱、旧5/6再算なし。ここではU2真上側の整数kの残存同値を公式根に接続するのみ、H3Exactの無条件閉鎖ではない。九入力閉鎖・cutを独自計上しない。\n').encode()
parent=up+'.olean'
cold="""from pathlib import Path as P
import os,hashlib,subprocess as s,sys,re
here=P(__file__).resolve().parent;sha=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
for ln in (here/'SHA256SUMS').read_text().splitlines():
 h,p=ln.split('  ',1);assert sha(here/p)==h
bin,u,phys=sys.argv[1:4];mode=sys.argv[4] if len(sys.argv)>4 else 'both';assert mode in ['audit','K','both'];bin=P(bin);u=P(u);pp=phys.split(':');assert '4.33.1' in s.check_output([bin/'lean','--version'],text=True)
for f,h in PINS:
 matches=[root/f for root in [u,*map(P,pp)] if (root/f).is_file()]
 assert matches and sha(matches[0])==h,(f,matches)
e={**os.environ,'PATH':str(bin)+':'+os.environ['PATH'],'LEAN_PATH':str(here/'delta')+':'+str(u)+':'+phys}
for cmd in [[str(bin/'lean'),'-j1','-M6000','-DwarningAsError=true',NAME+'.audit.lean'],[str(bin/'leanchecker'),'-v',NAME]]:
 if mode=='audit' and cmd[0].endswith('leanchecker'):continue
 if mode=='K' and cmd[0].endswith('/lean'):continue
 print('RUN',cmd[0].split('/')[-1],flush=True);s.run(cmd,cwd=here/'delta',env=e,check=True,timeout=115)
"""
for f in [parent]:
 assert (u/f).is_file()
pins=[(parent,hs((u/parent).read_bytes())),('ActualScalar661HighFiveSixLowerThirdNineSharp51AndLiveFA22ExactSplitDec26.olean','75504b7c6452e59f01e98244d941d1766f9ffe5e93e7d10f7c1bd56a0c92d6c4'),('U2AllTrueLowerNativeHighAxisSectorsAboveOneHalfOrOneThirdOfTheSeamAlreadyPayAllFourteenOfTheOriginalIntegerFiveOrSixOwnerPivotTestsAtEveryNativeCeilDec26.olean','8ae4fb83df53b81948560ded6b9a5ba289c2dcd56caa045a3edf23596817d8cc'),('U2TheOriginalHighNativeNonpayRawBranchOnlyNeedsAThirdOfTheSeamOnWideTrueFormatsAndAHalfInTheIntermediateStripBeforeItsActualPhysicalGateDec26.olean','9162eaafe96df7ccabc7313e642b9af5231fb4d1a5a44cf56720ec9584bbd137')]
data['restore.py']=('NAME='+repr(name)+'\nPINS='+repr(pins)+'\n'+cold).encode();data['SHA256SUMS']=''.join(hs(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode();arc=p/'H3-Actual-U1-First-200-And-U2-All-Variable-Integer-Pivots-Official-Exact-Root-Dec27.tar.xz'
with tarfile.open(arc,'w:xz') as tf:
 for k,v in sorted(data.items()):
  t=tarfile.TarInfo(k);t.size=len(v);tf.addfile(t,io.BytesIO(v))
print(arc.name,hs(arc.read_bytes()),arc.stat().st_size,len(data))
