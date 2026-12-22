"""Recorded-path rather than repo/archive inventory for 387. Audits pins; never runs Lean."""
import collections,csv,hashlib,json,re,sys
from pathlib import Path
R=Path.cwd()
closure=R/'h3-relink-1237/closure-387.tsv'
D=R/'h3-publish-1444/OfficialReplay/Recovery'
PINS=R/'h3-p38-recovery-0412/legacy-basis/1920/Archives/Endpoints-1920.tar/Endpoints/Replay/KERNEL-SELECTED-OBJECTS.tsv'
p={a[0]:a[-1] for line in PINS.read_text().splitlines() if len(a:=line.split('\t'))==3}
q={a[0]:a for line in closure.read_text().splitlines() if len(a:=line.split('\t'))>=5}
manual={
 'ThirdFiniteOverlapRecovered':('7c5913b81bcbe97f74c6aef89cd4edab1c1e2182902de37e68aafff45023cfe8','h3-recover-1300/overlap-exact'),
 'ThirdFiniteAllocationGridResidualNext':('6233b81d58db7bbb3da119b4913fa3707f34cc0b2ef4abe32152d7fc27859fa8','h3-1012-early/original-verified'),
 'ThirdHistoricalNegative387RestoredClosed':('ffb9bee7b65b867ca7225f86e99aca039f09b8448d320f5dac855aa567207812','h3-0857-early/legacy223-original/obj'),
 'ThirdHistoricalNegative387Next':('6300019bfb061bb6deeab35d96facec044b8c092cfeb224b77a8aa716f6c9900','h3-root-1444/Native387'),
 'ThirdOfficialAfterRestored387Ends':('4a0c2ec64ad4a464ba0fad15cccf89b6825e1ca3046ed1d32888ac9ba2fb7fcc','h3-root-1444/Native387'),
}
source=R/'h3-publish-0453/ThirdClosure'
needed=q.keys()|manual.keys()
for mod in ('ThirdFiniteAllocationGridLatestRestoredNext','ThirdFiniteAllocationGridResidualNext'):
 needed|=set(re.findall(r'^import (ThirdAlloc\S+)$',(source/(mod+'.lean')).read_text(),re.M))
groups={m for m in needed if re.fullmatch(r'ThirdAllocA\d+B\d+',m)}
assert len(groups)==52
needed=needed|{m for m in p if 'Residual' in m and m.split('Residual')[0] in groups}
stages=[*R.glob('h3-root-1444/A*'),*R.glob('h3-root-1419/A*'),
 R/'h3-1012-early/original-verified',R/'h3-recover-1300/fast',R/'h3-recover-1300/numeric-exact',
 R/'h3-publish-0453/ThirdClosure',R/'h3-0857-early/legacy223-original/obj',
 R/'h3-0857-early/wing4-original/obj',R/'h3-early-1207',R/'h3-cold-snapshot-1140']
stats=collections.Counter()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with (D/'NATIVE-387-SELECTION-1444.tsv').open('w') as out:
 w=csv.writer(out,delimiter='\t',lineterminator='\n')
 w.writerow(('module','expected_sha256','exact_seen','other_sha256','status'))
 for m in sorted(needed):
  if '.' in m and m.split('.')[0] in ('Init','Mathlib','Lean','Std'):continue
  if m in ('Init','Mathlib','Lean','Std'):continue
  n=m+'.olean'
  paths=[x/n for x in stages];row=q.get(m)
  if row and row[2]:paths.insert(0,R/row[2])
  if m in manual:
   ex,sub=manual[m];paths.insert(0,R/sub/n)
  else:ex=p.get(m) or (row[3] if row else '')
  got={sha(x):x for x in dict.fromkeys(paths) if x.is_file()}
  correct=ex in got
  verdict=('exact-known-path' if correct else 'pin-missing' if not ex else 'not-located-in-recorded-paths' if not got else 'same-name-different-sha')
  stats[verdict]+=1
  w.writerow((m,ex,'yes' if correct else 'no',','.join(sorted(h for h in got if h!=ex)),verdict))
print(dict(stats))
