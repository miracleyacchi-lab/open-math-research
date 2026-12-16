from mixed29 import *
mods=Path('mixed29.order').read_text().split()
assert mods==[f'Mixed{q}W29B{h}' for h in K]
src=''.join('import '+m+'\n' for m in mods)
name=f'radix_grid_{q}'
src+=f'''import OrbitFiveRadixSound29
import Mathlib.Tactic.FinCases

namespace RectangularH3.OrbitFixed28.Five.Radix29
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

/-- A mixed-radix degree h uses either its own checked product or
that of its reflected degree. The degree 150 is fixed. -/
theorem {name} : GridSpan {a} {b} {c} {s*n} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply grid_of_independent_blocks (s:={s}) (p:=5) (weightA {a} {n}) (weightB {a} {b} {n}) (weightC {a} {b} {c} {n})
  intro h
  fin_cases h
'''
for h in range(n):
 mh=(N-1-h)%n
 i=min(mh,h)
 assert i in K
 src+=f'  · exact has_block (a:={a}) (b:={b}) (c:={c}) (s:={s}) (n:={n}) (h:={h}) (e:={str(i<h).lower()}) (by decide) D{q}h{i}_ok\n'
src+=f'#print axioms {name}\nend RectangularH3.OrbitFixed28.Five.Radix29\n'
def emit(f,t):
 p=Path(f+'.lean')
 assert not p.exists() or p.read_text()==t
 if not p.exists():p.write_text(t)
emit(f'Mixed{q}W29Grid',src)
