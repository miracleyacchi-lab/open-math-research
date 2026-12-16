from pathlib import Path as P
import sys,json,re,subprocess
old=[tuple(map(int,s.split())) for s in P('prior').read_text().splitlines()]
names=set(old)
assert len(old)==len(names)==171
data=[]
for p in P('prior-plans.jsonl').read_text().splitlines():
 row=json.loads(p)
 tag='_'.join(map(str,row[:3])); file=P('MidAllMaskData'+tag+'.log')
 if file.exists() and file.with_suffix('.olean').is_file() and re.search('^exit 0 ',file.read_text(),re.M):
  data.append(row)
P('checked-plans.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in data))
assert len(data)
subprocess.run([sys.executable,'emit.py','checked-plans.jsonl'],check=True)
P('MidAllMaskDone.lean').rename('MidAllMaskDoneNext.lean')
keys=[tuple(row[:3]) for row in data]
assert len(keys)==len(set(keys)) and set(keys)<=names
after=[x for x in old if x not in keys]
P('after').write_text(''.join('%d %d %d\n'%x for x in after))
def stanza(label,ks):
 rows=[', '.join('(%d,%d,%d)'%k for k in ks[i:i+6]) for i in range(0,len(ks),6)]
 return f'def {label} : List (Nat × Nat × Nat) := [\n  '+',\n  '.join(rows)+']\n\n'
src='''import MidAllMaskDoneNext
import MidAllMaskResidual

namespace RectangularH3.Packet.AllMask
open SplitClip

set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

'''+stanza('selected22',keys)+stanza('remaining22',after)+f'''theorem remaining_exact22 :
    remaining.filter (fun k => decide (k ∉ selected22)) = remaining22 := by decide +kernel

theorem remaining_count22 :
    selected22.length = {len(keys)} ∧ remaining22.length = {len(after)} := by decide +kernel

theorem selected_grid22 : GridOn selected22 := by
  intro a b c h
  simp only [selected22,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with '''+' |\n    '.join(['⟨rfl,rfl,rfl⟩']*len(keys))+'\n'
src+=''.join('  · exact grid_%d_%d_%d\n'%k for k in keys)
src+='''
theorem remaining_iff22 : GridOn prior ↔ GridOn remaining22 := by
  rw [remaining_iff,← remaining_exact22]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selected22
  · exact selected_grid22 a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

#print axioms remaining_count22
#print axioms remaining_exact22
#print axioms selected_grid22
#print axioms remaining_iff22
end RectangularH3.Packet.AllMask
'''
P('MidAllMaskResidualNext.lean').write_text(src)
P('atlas.log').write_text(f'Wave18 explicit 200; Wave21 171; new {len(keys)}; remaining22 {len(after)}\n'
  +f'named lower {26430-len(after)}/26430\n'+''.join('%d %d %d\n'%k for k in keys))
