from pathlib import Path
import json,re,zipfile
z=zipfile.ZipFile('SquareH2-Recovered.zip')
left=json.load(open('left.json'))
table=z.read('proof/Square61.lean').decode().split('def spec')[0]
idx={'('+x+')':i for i,x in enumerate(re.findall('⟨(\\d+,\\d+),',table))}
assert len(idx)==61
out="""import SquareAssembly
open scoped Nat BigOperators
open ResearchVerification.Friedland.SquareH2
open ResearchVerification.Friedland.SquareH2.PivotWitness
open ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
namespace RestoredH2
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem fromRecord (i : Fin 61) (h : compactCheck i) :
    ResearchVerification.Friedland.SquareWidthAnchors.BoundedSquare (Square61.shape i).1 (Square61.shape i).2 :=
  Square61.at_width i (smaller_seed _ _ _ _ _ _ _ _ _ _ (compact_seed _ _ _ _ _ _ _ _ _ _ h))

"""
for j,(key,ps) in enumerate(left.items()):
 parent,name=key.rsplit('.',1)
 f,=Path('../submitted/reductions').glob('*.R3.'+parent+'.lean')
 code=f.read_text().split('def '+name+' : Prop :=')[1].split('\ndef ')[0].split('\ntheorem main')[0].strip()
 assert re.findall(r'\(\d+,\d+\)',code)==ps
 out+=f'-- R3.{key}\ndef goal{j} : Prop :=\n  {code}\n\ntheorem checked{j} : goal{j} := by\n  intro a m h\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at h\n'
 if len(ps)>1:out+='  rcases h with '+' | '.join('h' for _ in ps)+'\n'
 for p in ps:
  out+=f'  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h\n    exact fromRecord {idx[p]} verified_'+p[1:-1].replace(',','_')+'\n'
 out+=f'#print axioms checked{j}\n\n'
out+='end RestoredH2\n'
Path('Restore35.lean').write_text(out)
