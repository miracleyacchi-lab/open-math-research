"""Reuse the accepted mark-95 strategy, bundling same-mark items per guarded transaction."""
from pathlib import Path
import re,subprocess,sys
p=Path(__file__).resolve().parent.parent
w=p.parent.parent
old=w/'h3-publish-1522/Arms'
base=Path(__file__).resolve().parent
imports=['BandArmNWords1522','BandArmPhysicalRead1522','BandMixedData1522','BandNormalizedKernelBridge1200']
def text(n):return (old/f'{n}.lean').read_text()
def strip(s):return re.sub(r'(?m)^import .+\n','',s)
for i in range(1,17):
    bits=[]
    for lo in (0,6,12,18):
        subprocess.run([sys.executable,str(base/'generate_band_arm.py'),str(i),str(lo),str(lo+6)],check=True)
        bits.append(p/f'BandArmMark{i}Rows{lo}to{lo+6}1522.lean')
    for seg in range(4):
        subprocess.run([sys.executable,str(base/'gen_arm_consumer.py'),str(i),str(seg)],check=True)
    bits += [p/f'BandArmNormData{i}1522.lean']+[p/f'BandArmNorm{i}T{lo}1522.lean' for lo in (0,6,12,18)]
    merged=strip(text('BandArmNormMerge01522')).replace('M0','M'+str(i)).replace('wt 0 i w',f'wt {i} i w')
    t=int(i if i<5 else i-5)
    lab=f'(.{"inl" if i<5 else "inr"} {t})'
    prem=strip(text('BandArmNormPremises01522')).replace('M0',f'M{i}').replace('(.inl 0)',lab)
    cons=strip(text('BandPhysicalArm951522')).replace('M0',f'M{i}').replace('actual_mark95_arm_containment1522',f'actual_mark{i}_arm_containment1552').replace('(.inr 0)',f'(.inr {i})').replace('sparse_selected_zero1522 0 z',f'sparse_selected_zero1522 {i} z')
    (p/f'BandPhysicalMark{i}1552.lean').write_text('\n'.join('import '+m for m in imports)+'\n\n'+'\n'.join(strip(b.read_text()) for b in bits)+'\n'+merged+'\n'+prem+'\n'+cons)
    for b in bits:b.unlink()
for n in ['BandArmRead1522','BandArmNWords01522','BandArmNWords171522','BandArmNWords341522','BandArmNWords1522']:
    (p/f'{n}.lean').unlink()
