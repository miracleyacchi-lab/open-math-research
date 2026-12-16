from pathlib import Path as P
import sys,json,re,subprocess
old=[tuple(map(int,s.split())) for s in P('after').read_text().splitlines()]
names=set(old)
assert len(old)==len(names)
data=[]
for p in P('clip-plans.jsonl').read_text().splitlines():
 row=json.loads(p)
 tag='_'.join(map(str,row[:3])); file=P('MidAllMaskClipData'+tag+'.log')
 if file.exists() and file.with_suffix('.olean').is_file() and re.search('^exit 0 ',file.read_text(),re.M):
  data.append(row)
P('checked-clip-plans.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in data))
assert len(data)
subprocess.run([sys.executable,'emitclip.py','checked-clip-plans.jsonl'],check=True)

keys=[tuple(row[:3]) for row in data]
assert len(keys)==len(set(keys)) and set(keys)<=names
after=[x for x in old if x not in keys]
P('after-clip').write_text(''.join('%d %d %d\n'%x for x in after))
def stanza(label,ks):
 rows=[', '.join('(%d,%d,%d)'%k for k in ks[i:i+6]) for i in range(0,len(ks),6)]
 return f'def {label} : List (Nat × Nat × Nat) := [\n  '+',\n  '.join(rows)+']\n\n'
src='''import MidAllMaskClipDone
import MidAllMaskResidualNext

namespace RectangularH3.Packet.AllMaskClip
open SplitClip AllMask

set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

'''+stanza('selectedClip22',keys)+stanza('remainingClip22',after)+f'''theorem remaining_exact_clip22 :
    remaining22.filter (fun k => decide (k ∉ selectedClip22)) = remainingClip22 := by decide +kernel

theorem remaining_count_clip22 :
    selectedClip22.length = {len(keys)} ∧ remainingClip22.length = {len(after)} := by decide +kernel

theorem selected_grid_clip22 : GridOn selectedClip22 := by
  intro a b c h
  simp only [selectedClip22,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with '''+' |\n    '.join(['⟨rfl,rfl,rfl⟩']*len(keys))+'\n'
src+=''.join('  · exact gridclip_%d_%d_%d\n'%k for k in keys)
src+='''
theorem remaining_iff_clip22 : GridOn prior ↔ GridOn remainingClip22 := by
  rw [remaining_iff22,← remaining_exact_clip22]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selectedClip22
  · exact selected_grid_clip22 a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

#print axioms remaining_count_clip22
#print axioms remaining_exact_clip22
#print axioms selected_grid_clip22
#print axioms remaining_iff_clip22
end RectangularH3.Packet.AllMaskClip
'''
P('MidAllMaskClipResidual.lean').write_text(src)
P('atlas-clip.log').write_text(f'Wave18 explicit 200; previous subset {len(old)}; clipped new {len(keys)}; remainingClip22 {len(after)}\n'
  +f'named lower {26430-len(after)}/26430\n'+''.join('%d %d %d\n'%k for k in keys))
