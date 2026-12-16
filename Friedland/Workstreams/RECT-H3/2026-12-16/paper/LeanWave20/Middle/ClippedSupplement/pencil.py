from pathlib import Path as P
def gates(x):
 a,b,c=x
 r=(a*b*c+a+b+c-3)//(a+b+c-2)
 def gate(a,b,c):
    t=min(a,r//(c//2))
    return a<=b and c>=2 and c%2==0 and t>=3 and 2*a*b<=2*r+t*(a+b-2)
 return [gate(a,b,c),gate(a,c,b),gate(b,c,a)]
def keys(f):return [tuple(map(int,s.split())) for s in P(f).read_text().splitlines()]
old=keys('unresolved20A')
others=[k for k in old if not any(gates(k))]
good=[k for k in old if any(gates(k))]
print('tested',len(old),'passing any',len(good),'remaining',len(others))
print('by axis c,b,a',*(sum(gates(x)[i] for x in old) for i in range(3)))
for x in good: print(*x, gates(x))
P('unresolved20B').write_text(''.join('%d %d %d\n'%x for x in others))
s='''import MidSplitClipResidual
import PencilWideGate

/-! Count Wide.Certified on the literal post-overlay list, across all
three orientations; derive the corresponding actual GridSpan reduction. -/
namespace RectangularH3.Packet.SplitClip
open ShortPencil
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

def widePass (k : ℕ × ℕ × ℕ) : Bool :=
  decide (Wide.Certified k.1 k.2.1 k.2.2)

def accepted : List (ℕ × ℕ × ℕ) := [
  '''+', '.join('(%d,%d,%d)'%k for k in good)+''']

def remainder := residual.filter (fun k => !widePass k)

theorem accepted_exact : residual.filter widePass = accepted := by decide +kernel
theorem remainder_length : remainder.length = 184 := by decide +kernel

theorem accepted_grid : GridOn accepted := by
  intro a b c hm
  rw [← accepted_exact] at hm
  exact Wide.certified_grid (of_decide_eq_true (List.mem_filter.mp hm).2)

theorem remainder_iff : GridOn prior ↔ GridOn remainder := by
  rw [residual_iff]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hw : Wide.Certified a b c
  · exact Wide.certified_grid hw
  exact h a b c (List.mem_filter.mpr ⟨hm,by simp [widePass,hw]⟩)

#print axioms accepted_exact
#print axioms remainder_length
#print axioms accepted_grid
#print axioms remainder_iff
end RectangularH3.Packet.SplitClip
'''
P('MidSplitClipWide.lean').write_text(s)
