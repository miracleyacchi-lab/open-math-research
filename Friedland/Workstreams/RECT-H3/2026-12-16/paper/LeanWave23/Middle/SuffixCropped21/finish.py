from pathlib import Path as P
import json, re, sys,subprocess
prior=[tuple(map(int,s.split())) for s in P('prior').read_text().splitlines()]
seen={}
for fn in sys.argv[1:]:
 for line in P(fn).read_text().splitlines():
  row=json.loads(line);key=tuple(row[:3])
  if len(row)==3 or key in seen:continue
  tag='%d_%d_%d'%key
  ff=P('MidCropData'+tag)
  if not ff.with_suffix('.log').is_file() or not ff.with_suffix('.olean').is_file():continue
  if not re.search(r'^exit 0 ',ff.with_suffix('.log').read_text(),re.M):continue
  seen[key]=row
keys=[key for key in prior if key in seen]
assert len(keys)==len(seen) and keys and len(set(prior))==len(prior)
after=[key for key in prior if key not in seen]
P('checked-plans.jsonl').write_text(''.join(json.dumps(seen[k],separators=(',',':'))+'\n' for k in keys))
subprocess.run([sys.executable,'emit.py','checked-plans.jsonl'],check=True)
P('after').write_text(''.join('%d %d %d\n'%k for k in after))
tags=['%d_%d_%d'%k for k in keys]
src='import MidCropFree\n'
if any(len(row)==8 for row in seen.values()):src+='import MidCropGate\n'
src+=''.join(f'import MidCropData{tag}\n' for tag in tags)
src+='\nnamespace RectangularH3.Packet.Crop\n\n'
src+='\n'.join(P('MidCropProof'+tag+'.inc').read_text() for tag in tags)
src+='\nend RectangularH3.Packet.Crop\n'
P('MidCropDone.lean').write_text(src)
def stanza(label,ks):
 rows=[', '.join('(%d,%d,%d)'%k for k in ks[i:i+6]) for i in range(0,len(ks),6)]
 return f'def {label} : List (Nat × Nat × Nat) := [\n  '+',\n  '.join(rows)+']\n\n'
src='''import MidCropDone
import MidAllMaskClipResidual

namespace RectangularH3.Packet.Crop
open SplitClip AllMaskClip

set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

'''+stanza('selected23',keys)+stanza('remaining23',after)+f'''theorem remaining_exact23 :
    remainingClip22.filter (fun k => decide (k ∉ selected23)) = remaining23 := by decide +kernel

theorem selected_exact23 :
    selected23.filter (fun k => decide (k ∈ remainingClip22)) = selected23 ∧
      selected23.Nodup := by decide +kernel

theorem remaining_count23 :
    selected23.length = {len(keys)} ∧ remaining23.length = {len(after)} := by decide +kernel

theorem selected_grid23 : GridOn selected23 := by
  intro a b c h
  simp only [selected23,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with '''+' |\n    '.join(['⟨rfl,rfl,rfl⟩']*len(keys))+'\n'
src+=''.join('  · exact grid_%d_%d_%d\n'%k for k in keys)
src+='''
theorem remaining_from_clip22 : GridOn remainingClip22 ↔ GridOn remaining23 := by
  rw [← remaining_exact23]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selected23
  · exact selected_grid23 a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

theorem remaining_iff23 : GridOn prior ↔ GridOn remaining23 :=
  remaining_iff_clip22.trans remaining_from_clip22

#print axioms selected_exact23
#print axioms remaining_exact23
#print axioms remaining_count23
#print axioms selected_grid23
#print axioms remaining_iff23
end RectangularH3.Packet.Crop
'''
P('MidCropResidual.lean').write_text(src)
P('atlas.log').write_text(f'Wave18 explicit 200; Wave22 explicit {len(prior)}; Wave23 new {len(keys)}; Wave23 residual {len(after)}\n'
 +f'named middle lower {26430-len(after)}/26430\n'+''.join('%d %d %d\n'%k for k in keys))
