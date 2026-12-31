import sys
items={}
for l in open('/home/claude/u2work/auto/M.items'):
    t,d,g=l.split(); items[g]=(t,d)
ok=[x.strip() for x in open('/home/claude/u2work/auto/transferredE.txt') if x.strip()]
pairs=[(items[g][1],g,items[g][0]) for g in ok]
out=[]
out.append('''import ClaudeR1326
import JoinedClaudeE
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-- Union of the existential hypotheses of existing GridSpan theorems
(absorbed automatically in AutoMain, kernel-transferred in JoinedClaudeE).
Each disjunct `ClaudeAuto.MDk a b c` is `∃ data, hypotheses` of one
existing theorem; the list of source theorems is in auto/absorbed_main.md. -/''')
out.append('def bandAuto (a b c:ℕ) : Prop :=\n  '+' ∨\n  '.join(f'{d} a b c' for d,g,t in pairs))
def prf(i):
    d,g,t=pairs[i]
    if i==len(pairs)-1: return f'{g} _ _ _ st h{i}'
    return f'(h{i}.elim (fun h => {g} _ _ _ st h) fun h{i+1} =>\n    {prf(i+1)})'
out.append('theorem gridAuto {a b c:ℕ} (st:Strict a b c) (h0:bandAuto a b c) :\n    GridSpan a b c (expected a b c) :=\n  '+prf(0))
out.append('''/-- Remove every format closed by an absorbed existing theorem. -/
def after1327 (S:Scope) : Scope := rest1160 bandAuto (after1326 S)

/-- R is equivalent to the port on `after1327 S`, with no hypothesis. -/
theorem r1327 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1327 S) :=
  r1326.trans (portRest (fun st p _=>gridAuto st p))

#print axioms r1327
end RectangularH3.ClaudeU2''')
open('ClaudeR1327.lean','w').write('\n\n'.join(out)+'\n')
print(len(pairs))
