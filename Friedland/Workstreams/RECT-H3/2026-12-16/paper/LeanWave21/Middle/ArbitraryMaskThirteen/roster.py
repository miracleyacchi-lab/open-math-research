from pathlib import Path as P
import re,sys
a=P(sys.argv[1]).read_text()
old=[tuple(map(int,s.split())) for s in P('prior').read_text().splitlines()]
keys=[tuple(map(int,m.split('_'))) for m in re.findall(r'^theorem grid_([\d_]+) :',a,re.M)]
assert len(keys)==len(set(keys)) and set(keys)<=set(old)
after=[x for x in old if x not in keys]
P('after').write_text(''.join('%d %d %d\n'%x for x in after))
def stanza(label,ks):
 rows=[', '.join('(%d,%d,%d)'%k for k in ks[i:i+6]) for i in range(0,len(ks),6)]
 return f'def {label} : List (Nat × Nat × Nat) := [\n  '+',\n  '.join(rows)+']\n\n'
src='''import MidAllMaskDone
import MidSplitClipWide

namespace RectangularH3.Packet.AllMask
open SplitClip

set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

'''+stanza('selected',keys)+stanza('remaining',after)+f'''theorem remaining_exact :
    remainder.filter (fun k => decide (k ∉ selected)) = remaining := by decide +kernel

theorem remaining_count :
    selected.length = {len(keys)} ∧ remaining.length = {len(after)} := by decide +kernel

theorem selected_grid : GridOn selected := by
  intro a b c h
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with '''+' |\n    '.join(['⟨rfl,rfl,rfl⟩']*len(keys))+'\n'
src+=''.join('  · exact grid_%d_%d_%d\n'%k for k in keys)
src+='''
theorem remaining_iff : GridOn prior ↔ GridOn remaining := by
  rw [remainder_iff,← remaining_exact]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selected
  · exact selected_grid a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

#print axioms remaining_count
#print axioms remaining_exact
#print axioms selected_grid
#print axioms remaining_iff
end RectangularH3.Packet.AllMask
'''
P('MidAllMaskResidual.lean').write_text(src)
print('initial Wave18 roster',200,'post Wave20',len(old),'new',len(keys),'remaining',len(after),'named lower union',26430-len(after))
for k in keys:print(*k)
