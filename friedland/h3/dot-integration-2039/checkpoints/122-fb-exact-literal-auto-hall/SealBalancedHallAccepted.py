from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED
import hashlib,json,re,sys
D=Path(__file__).resolve().parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert len(sys.argv)==2 and sys.argv[1] in ['generic','actual']
actual=sys.argv[1]=='actual'
modules=['FBAutoDone1161'] if actual else ['FBAutoHallRows']
out=D/('H3_Dot_FBAutoDone1161_2039.zip' if actual else 'H3_Dot_FBBalancedLiteralHall2039.zip')
assert not out.exists()
runner='RunAutoDone1161.py' if actual else 'RunBalancedHallSmallBatch.py'
names=[runner,'RunBalancedHallAndActualBatch.py','RunAutoHallRowsChangedBatch.py','SealBalancedHallAccepted.py','BALANCED-HALL-COVERAGE-CANDIDATE.txt']
if not actual:names+=['BALANCED-ROW-COUNTS-FINAL-PASS.txt','FBAutoHallRows.attempt1.lean.txt','FBAutoHallRows.attempt1.strict.log','FBAutoHallRows.attempt1.strict.stats','FBAutoHallRows.attempt2.lean.txt','FBAutoHallRows.attempt2.strict.log','FBAutoHallRows.attempt2.strict.stats','RunAutoHallRowsChangedBatch-V3.py.txt','FBAutoHallRowsType.attempt1.lean.txt','FBAutoHallRows-scoreProof-source.lean.txt','FBAutoHallRowsType-scoreProof-source.lean.txt']
proofs=[]
for m in modules:
 notes=[]
 for mode,n in [('strict',m),('type',m+'Type'),('kernel',m)]:
  log=D/(n+'.'+mode+'.log');stats=D/(n+'.'+mode+'.stats')
  data=json.loads(stats.read_text());assert data['returncode']==0,stats
  text=log.read_text()
  assert 'error:' not in text and 'warning:' not in text,log
  axioms=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S)
  if mode!='kernel':
   assert axioms,log
   for a in axioms:assert {x.strip() for x in a.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},log
  else:assert 'replaying '+m in text,log
  notes.append(f'{mode}: {data["seconds"]}s, exit0, logSHA={h(log)}, statsSHA={h(stats)}')
  names += [log.name,stats.name]
 src=D/(m+'.lean');typ=D/(m+'Type.lean');obj=D/(m+'.olean')
 for p in [src,typ,obj]:assert p.exists() and p.stat().st_size>0
 proofs += [f'{m}: sourceSHA={h(src)}, typeSourceSHA={h(typ)}, objectSHA={h(obj)}',*notes]
 names += [src.name,typ.name,obj.name]
p=D/('AUTO-DONE1161-FINAL-PASS.txt' if actual else 'BALANCED-LITERAL-HALL-FINAL-PASS.txt')
scope='Exact actual existing done1161 positive membership only under all original numeric and scanV guards; not a new cut.' if actual else 'Pure deterministic arithmetic sufficient check of literal HallRows data. True proves HallRows; false INCONCLUSIVE. No original H3 shape counted as newly closed.'
p.write_text(scope+'\nLean 4.33.1, pinned Mathlib 0df444a360eaa60ab8c11cda51a86af692955474; strict, exact type and independent K accepted, allowed axiom subset only. All earlier candidate and attempted failure evidence in separate files is nonaccepted provenance.\n'+'\n'.join(proofs)+'\n')
names.append(p.name)
if actual:
 # Accepted generic object identities point to prior separate custody, no raw re-run.
 dep=['FBBalancedRowCounts.olean','FBAutoHallRows.olean','FBHallExistingCheckPlan.olean','SelectedActualPlanMini2039.olean']
 d=D/'AutoDone1161-accepted-input-sha256.txt'
 d.write_text(''.join(h(D/n)+'  '+n+'\n' for n in dep));names.append(d.name)
manifest=''.join(h(D/n)+'  '+n+'\n' for n in names)
with ZipFile(out,'w',ZIP_DEFLATED,compresslevel=6) as z:
 for n in names:z.write(D/n,n)
 z.writestr('SHA256SUMS',manifest)
with ZipFile(out) as z:
 assert z.testzip() is None
 for line in z.read('SHA256SUMS').decode().splitlines():
  digest,n=line.split('  ');assert hashlib.sha256(z.read(n)).hexdigest()==digest
print(p.read_text())
print(out.name,out.stat().st_size,h(out),len(names),'verified')
