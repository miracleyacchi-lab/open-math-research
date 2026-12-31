items={}
for l in open('/home/claude/u2work/auto/NX.items'):
    t,d,g=l.split(); items[g]=(t,d)
ok=[x.strip() for x in open('/home/claude/u2work/auto/transferredH.txt') if x.strip()]
pairs=[(items[g][1],g,items[g][0]) for g in ok]
out=['''import ClaudeR1328
import JoinedClaudeH
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-- Second batch of absorbed existing theorems (AutoN: env65 modules in the
main path order; AutoGen2: conclusions with fixed or composite format
arguments), kernel-transferred in JoinedClaudeH.  Source theorems:
stage8/tables/NX.items. -/''']
out.append('def bandAuto2 (a b c:ℕ) : Prop :=\n  '+' ∨\n  '.join(f'{d} a b c' for d,g,t in pairs))
def prf(i):
    d,g,t=pairs[i]
    if i==len(pairs)-1: return f'{g} _ _ _ st h{i}'
    return f'(h{i}.elim (fun h => {g} _ _ _ st h) fun h{i+1} =>\n    {prf(i+1)})'
import sys; sys.setrecursionlimit(10000)
out.append('theorem gridAuto2 {a b c:ℕ} (st:Strict a b c) (h0:bandAuto2 a b c) :\n    GridSpan a b c (expected a b c) :=\n  '+prf(0))
out.append('''/-- Remove every format closed by the second absorbed batch. -/
def after1329 (S:Scope) : Scope := rest1160 bandAuto2 (after1328 S)

/-- R is equivalent to the port on `after1329 S`, with no hypothesis. -/
theorem r1329 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1329 S) :=
  r1328.trans (portRest (fun st p _=>gridAuto2 st p))

#print axioms r1329
end RectangularH3.ClaudeU2''')
open('ClaudeR1329.lean','w').write('\n\n'.join(out)+'\n')
print(len(pairs))
