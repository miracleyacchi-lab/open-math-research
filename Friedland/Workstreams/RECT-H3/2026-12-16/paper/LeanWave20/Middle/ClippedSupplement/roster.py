from pathlib import Path as P
def keys(f):return [tuple(map(int,s.split())) for s in P(f).read_text().splitlines()]
old=keys('unresolved18A'); after8=keys('unresolved19A')
assert len(old)==len(set(old))==200 and len(after8)==len(set(after8))==192
new=[k for k in old if k not in after8]
assert len(new)==8
solved=[(13,13,30),*new,(24,24,51),(21,53,134)]
assert set(solved)<=set(old) and len(set(solved))==11
after=[x for x in old if x not in solved]
assert len(after)==189 and len(set(after))==189
P('unresolved20A').write_text(''.join('%d %d %d\n'%x for x in after))
def stanza(label,ks):
    rows=[]
    for i in range(0,len(ks),6):rows.append(', '.join('(%d,%d,%d)'%k for k in ks[i:i+6]))
    return f'def {label} : List (Nat × Nat × Nat) := [\n  '+',\n  '.join(rows)+']\n\n'
s='''import MidSplitClipTest

/-! This computation is only about the explicit Wave 18 residual list.
The actual tensor witnesses are checked separately. -/
namespace RectangularH3.Packet.SplitClip

set_option maxHeartbeats 2400000
set_option maxRecDepth 4200

'''+stanza('prior',old)+stanza('solved',solved)+stanza('residual',after)+'''theorem residual_exact :
    prior.filter (fun k => decide (k ∉ solved)) = residual := by decide +kernel

theorem residual_size :
    prior.length = 200 ∧ solved.length = 11 ∧ residual.length = 189 := by decide +kernel

theorem solved_present : solved.all (fun k => decide (k ∈ prior)) = true := by decide +kernel

#print axioms residual_exact
#print axioms residual_size
#print axioms solved_present
end RectangularH3.Packet.SplitClip
'''
P('MidSplitClipRoster.lean').write_text(s)
s='''import MidSplitClipRoster
import MidSplitClipCovered
import MidSplitClipProof1
import MidSplitClipProof0
import Q13TerminalFixed20

namespace RectangularH3.Packet.SplitClip

def GridOn (ks : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ a b c, (a,b,c) ∈ ks → GridSpan a b c (expected a b c)

theorem solved_grid : GridOn solved := by
  intro a b c h
  simp only [solved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with '''+' |\n      '.join(['⟨rfl,rfl,rfl⟩']*len(solved))+'''
  · exact QuotientBinary.seed_13_13_30_window
'''+''.join('  · exact grid_%d_%d_%d\n'%k for k in solved[1:])+'''
/-- This is a reduction only for `prior`, not all possible H3 parameters. -/
theorem residual_iff : GridOn prior ↔ GridOn residual := by
  rw [← residual_exact]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ solved
  · exact solved_grid a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

#print axioms solved_grid
#print axioms residual_iff
end RectangularH3.Packet.SplitClip
'''
P('MidSplitClipResidual.lean').write_text(s)
