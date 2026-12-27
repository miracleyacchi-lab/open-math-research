NAME='ActualU1CurrentAndAllU2IntegerPivotHighExactDec27'
PINS=[('ActualFirst200OnlyScalar661HighFiveSixLowerThirdNineSharp51LiveFA22ExactSplitDec26.olean', '1de94a35a1191a7ea5f57cac45788d7950b8290eb049adb58205f66677a4d827'), ('ActualScalar661HighFiveSixLowerThirdNineSharp51AndLiveFA22ExactSplitDec26.olean', '75504b7c6452e59f01e98244d941d1766f9ffe5e93e7d10f7c1bd56a0c92d6c4'), ('U2AllTrueLowerNativeHighAxisSectorsAboveOneHalfOrOneThirdOfTheSeamAlreadyPayAllFourteenOfTheOriginalIntegerFiveOrSixOwnerPivotTestsAtEveryNativeCeilDec26.olean', '8ae4fb83df53b81948560ded6b9a5ba289c2dcd56caa045a3edf23596817d8cc'), ('U2TheOriginalHighNativeNonpayRawBranchOnlyNeedsAThirdOfTheSeamOnWideTrueFormatsAndAHalfInTheIntermediateStripBeforeItsActualPhysicalGateDec26.olean', '9162eaafe96df7ccabc7313e642b9af5231fb4d1a5a44cf56720ec9584bbd137')]
from pathlib import Path as P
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
