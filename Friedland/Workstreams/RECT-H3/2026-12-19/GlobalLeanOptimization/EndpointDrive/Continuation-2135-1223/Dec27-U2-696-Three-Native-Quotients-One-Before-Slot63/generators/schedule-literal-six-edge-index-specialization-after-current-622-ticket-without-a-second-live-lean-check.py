from pathlib import Path as P
import subprocess as S,time,sys
d=P(__file__).resolve().parent;p=d.parent;sel=p/'selected'
a=next(f for f in sel.glob('U2AllSixOriginalPostquotientEdges*ExactFinCastR2.lean'))
src=a.read_text()
old=':=by decide +kernel'
for key in ['have h₂:', 'have h₃:']:
 line=next(l for l in src.splitlines()if key in l)
 assert line.endswith(old)
 src=src.replace(line,line[:-len(old)]+''':=by
  intro j i t
  fin_cases j <;> fin_cases i <;> fin_cases t <;> apply Fin.ext <;> decide +kernel''')
src=src.replace('import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv','import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv\nimport Mathlib.Tactic.FinCases')
n=a.stem+'ConcreteIndexR3'
f=sel/(n+'.lean')
if f.exists(): assert f.read_text()==src
else:f.write_text(src)
if '--source-only' in sys.argv:sys.exit(0)
phase=d/'positive-fixed-input-R2-and-early-six-real-edges.log';phase2=d/'exact-native-and-true-common-supply-cold-after-current-R2.log'
tail=next(x for x in sel.glob('U2The622ActualTailPairs*ExactFinCastR2.lean')).stem
assert (p/'future-ordinary-units'/tail/'source-inputs.json').is_file(), 'wait until prior 622 has been submitted'
hold=p/'hold-new-U2-checks-until-U5-U4';marker='single-lane-true-six-formulas-index-specialization-R3'
if not hold.exists():hold.write_text(marker+'\n')
assert hold.read_text().strip()==marker
start=time.monotonic()
while 'source-cast-R2 end or diagnosed'not in phase.read_text()or 'unissued; previous priority hold'not in phase2.read_text():
 if time.monotonic()-start>2400:sys.exit('did not verify release of both prior controllers; no duplicate')
 time.sleep(1)
assert hold.read_text().strip()==marker
save=d/'preserved-queue-marker-after-actual-six-edge-index-specialization'
hold.rename(save)
def run(m):
 f=sel/(m+'.lean');assert f.is_file(),m
 if (sel/(m+'.olean')).exists():print('reusing accepted '+m,flush=True);return 0
 if (p/'future-ordinary-units'/m/'strict.time').exists():print('old diagnostic retained '+m,flush=True);return 1
 rc=S.run([sys.executable,str(p/'one-ordinary-math-unit-without-duplicate-work-on-original-twelve-and-all-true-physical-banks-after-official-cold.py'),m]).returncode
 print('one U2 FIFO outcome',m,rc,flush=True)
 if rc==75:sys.exit(75)
 return rc
def one(gl):return next(i.stem for i in sel.glob(gl)if not i.stem.endswith('.audit'))
run(n)
# Previously scheduled actual physical arguments from which the 6 post-quotient maps are obtained.
if(sel/(tail+'.olean')).is_file():
 k=one('U2EveryAnnihilatorOfThe696*ExactFinCastR2.lean')
 if run(k)==0:
  run(one('U2TheSeventyFourGenuineOwnerPolarMaps*ExactFinCastR2.lean'))
  run(one('U2TheSevenOriginalGaleEquations*ExactFinCastR2.lean'))
# Check exact analytically uniform main claim early, source dependencies only (no second rank elimination).
for gl in ['U2AnySevenBy74GenuineRawCertificateOnFourteenBy55NeedsAtLeast696*Dec27.lean','U2TheSameOriginalSparse696RawFloorAtItsActualPrescribed*Dec27.lean']:
 run(one(gl))
print('releasing single lane to original remaining G, owner, and packed reductions',flush=True)
# Whole prior follower was stopped before the first unit when marker was active. It reuses .olean directly.
S.run([sys.executable,str(d/'continue-authentic-proof-after-current-real-R2-strict-sequence-without-one-more-parallel-ticket.py')],check=True)
