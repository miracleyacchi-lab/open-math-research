#!/usr/bin/env python3
"""Metadata-only literal source transcription. No numeric QR scan, no rank calculation.
Uses exactly the frozen 596 keys from existing native summed vertex plan.
"""
from pathlib import Path
import hashlib,json,csv
root=Path(__file__).resolve().parent
source=root.parent/'h3-dot-fa-window/FA-QR-native-summed-vertex-plan.json'
raw=source.read_bytes();sha=hashlib.sha256(raw).hexdigest()
assert sha=='f13a8ab90ee7bf174b31223b5848ae806afdbacfad045b2ed67f7e7c58b5806a'
ledger=json.loads(raw)
keys=[tuple(z[n] for n in ('a','b','c','r','t','k')) for z in ledger]
assert len(keys)==596 and len(set(keys))==596 and len({(a,b,r) for a,b,c,r,t,k in keys})==596
assert all(all(type(x) is int and x>=0 for x in z) for z in keys)
# Do not inspect prior vertex winners, re-evaluate any gate, or search g/w.
chunks=[keys[i:i+12] for i in range(0,len(keys),12)]
assert len(chunks)==50 and [z for xs in chunks for z in xs]==keys
out=root/'qr-native-roster596-source2039';assert not out.exists();out.mkdir()
with (out/'literal-keys-596.tsv').open('x',newline='') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['ledger_index','chunk','a','b','c','r','t','k'])
 for i,z in enumerate(keys):w.writerow([i,i//12,*z])
prefix='qrNativeRosterChunk'
def nm(i):return f'{prefix}{i:02d}_2039'
def pf(i):return f'{prefix}{i:02d}OK2039'
lines=['import QRNativeRosterArithmetic2039','',f'/- SOURCE ONLY literal data, exact SHA {sha}.',
 '   Entries are planning keys; numerical checks and original geometry remain pending. -/',
 'namespace FAHall2039','set_option Elab.async false','']
for j,xs in enumerate(chunks):
 lines.append(f'def {nm(j)} : List QRNativeRosterKey2039 := [')
 for i,z in enumerate(xs):lines.append('  ⟨'+','.join(map(str,z))+'⟩'+(',' if i+1<len(xs) else ''))
 lines.extend([']',''])
lines.append('def qrNativeRosterChunks5962039 : List (List QRNativeRosterKey2039) := [')
lines.extend('  '+nm(i)+(',' if i+1<len(chunks) else '') for i in range(len(chunks)))
lines.extend([']','','def qrNativeRoster5962039 : List QRNativeRosterKey2039 := qrNativeRosterChunks5962039.flatten','','end FAHall2039',''])
(out/'QRNativeRoster596Data2039.lean').write_text('\n'.join(lines))
shardNames=[]
for i in range(0,len(chunks),5):
 shard=i//5;mod=f'QRNativeRosterCertificatesShard{shard:02d}_2039';shardNames.append(mod)
 lines=['import QRNativeRoster596Data2039','','/- SOURCE ONLY; do not run without explicit bounded slot. -/','namespace FAHall2039','set_option Elab.async false','set_option maxHeartbeats 30000000','set_option maxRecDepth 100000','']
 for j in range(i,min(len(chunks),i+5)):
  lines.extend([f'theorem {pf(j)} : {nm(j)}.all qrNativeKeyOK2039=true := by','  decide +kernel',f'#print axioms {pf(j)}',''])
 lines.extend(['end FAHall2039','']);(out/(mod+'.lean')).write_text('\n'.join(lines))
# Final assembly is source only; requires all actual shard proofs. No geometry.
lines=['import '+m for m in shardNames]+['','/- SOURCE ONLY. Actual assembly only after every shard is accepted. -/','namespace FAHall2039','set_option Elab.async false','',
 'theorem qrNativeRoster596AllOK2039 : qrNativeRoster5962039.all qrNativeKeyOK2039=true := by',
 '  unfold qrNativeRoster5962039','  apply qrNativeRosterAll_of_chunks2039','  simp only [qrNativeRosterChunks5962039,List.all_cons,List.all_nil,']
for i in range(0,len(chunks),5):
 lines.append('    '+','.join(pf(j) for j in range(i,min(i+5,len(chunks))))+',')
lines+=['    Bool.true_and]','#print axioms qrNativeRoster596AllOK2039','end FAHall2039',''];(out/'QRNativeRoster596Combined2039.lean').write_text('\n'.join(lines))
(out/'QRNativeRoster596PaidBridge2039.lean').write_text('''import QRNativeRoster596Combined2039
import QRNativeRosterGuardBridge2039

/- SOURCE ONLY. Geometry remains an explicit genuine producer at every
   matched key. No other original finite guards or rows are removed. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039 FAHall2039

def qrNativeRoster596Check2039 (x : RankRow2039) : Bool :=
  qrNativeRosterHit2039 qrNativeRoster5962039 x.a x.b x.r

theorem qrNativeRoster596PaidSound2039 {B : Scope}
    (geometry : ∀z∈qrNativeRoster5962039, QRNativeGuardedGeometry2039 B z)
    (x : RankRow2039) (hit : qrNativeRoster596Check2039 x=true) :
    ExactGridRowCover2039 B x :=
  qrNativeRosterCover_sound2039 qrNativeRoster5962039 qrNativeRoster596AllOK2039 geometry x hit

#print axioms qrNativeRoster596PaidSound2039
end RectangularH3.DotFiniteNarrow2039
''')
for name in ['QRNativeRosterArithmetic2039.lean','QRNativeRosterGuardBridge2039.lean']:
 (out/name).write_bytes((root/name).read_bytes())
(out/'SOURCE-STATUS.md').write_text(f'''# QR596 literal roster source only\nFrozen planning ledger: `FA-QR-native-summed-vertex-plan.json`, SHA {sha}. 596 unique `(a,b,c,r,t,k)` and `(a,b,r)` keys. 50 chunks, 12 entries per chunk except final8. Ten shard sources, 5 chunks each. No prior vertex data was interpreted or recomputed; no numeric `w` or `g` sweep, no Lean check, no rank search. All generated `decide +kernel` proof sources remain unrun.\nPure `qrNativeKeyOK2039` uses the accepted constant-vertex scanner from QRNativeCycleSummedArithmeticV3_2039, literal numerical width/rank/endpoint gates and exact minimal t via finite List.range. Actual guard bridge consumes the original accepted `ExactRowGuard2039 B` (all seven antecedents, original literalFiniteWindow0031), `rankHighNumeric_eq2039` and exact original `direct_rank_top_window0711`; the literal high rank is obtained from that window, never inferred from the candidate list. Exact geometry producer is a hypothesis and cannot be supplied by arithmetic. The final direct paidSound type matches the existing `ExactGridRowCover2039` API. No actual FA membership/Box193/F1275/H3 claim.\nDo not run proofs until parent explicitly authorizes a bounded shard. No full596 actual scan while physical geometry unresolved.\n''')
manifest=''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n' for p in sorted(out.iterdir()) if p.is_file())
(out/'SOURCE-MANIFEST.sha256').write_text(manifest)
print('literal keys',len(keys),'chunks',len(chunks),'shards',len(shardNames),'manifest sha',hashlib.sha256(manifest.encode()).hexdigest())
