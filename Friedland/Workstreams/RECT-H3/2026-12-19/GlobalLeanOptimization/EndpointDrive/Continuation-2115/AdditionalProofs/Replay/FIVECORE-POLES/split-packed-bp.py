from pathlib import Path
import sys
w=Path(sys.argv[1])
for key in sys.argv[2:]:
 n=35; step=4
 m='FiveCore_'+key+'Packed'
 s=(w/'src'/(m+'.lean')).read_text()
 idx=s.index('set_option maxRecDepth 20000 in\nset_option maxHeartbeats 20000000')
 ns='RectH3.Generated.FiveCore_'+key
 base=m+'Base'
 (w/'src'/(base+'.lean')).write_text(s[:idx]+'end '+ns+'\n')
 proof=s[s.index('theorem actualCotangentCheck'):]
 names=[]
 fortext=[
 'pack radix (List.ofFn (fun j => (exactMinor I j).val)) = sourcePacked I',
 '∀ j, (if I=j then 1 else 0) + 1009 * carry I j < radix',
 '(∑ k : Fin 35, (cotangentInv I k).val * sourcePacked k) = radix^I.val + 1009 * pack radix (List.ofFn (carry I))'
 ]
 h=['readback','bound','dot']
 for a in range(0,n,step):
  u=min(a+step,n); l=u-a
  sub=m+f'Chunk{a:02d}';names.append(sub)
  text=f'''import {base}
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace {ns}
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def row{a:02d} (j : Fin {l}) : Fin {n} := ⟨{a}+j.val,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
'''
  for name,t in zip(h,fortext):
   text+=f'''theorem {name}{a:02d} (i : Fin {l}) : {t.replace('I',f'(row{a:02d} i)').replace('cotangent(row'+f'{a:02d}'+' i)nv','cotangentInv')} := by
  fin_cases i <;> decide +kernel
#print axioms {name}{a:02d}
'''
  (w/'src'/(sub+'.lean')).write_text(text+'end '+ns+'\n')
 text=''.join('import '+x+'\n' for x in names)+f'''import Lean.Elab.Tactic.Omega
namespace {ns}
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
'''
 for name,t,target in zip(h,fortext,['sourcePackedReadback','packedCarryBound','packedDot']):
  text+=f'theorem {target} (i : Fin {n}) : {t.replace(" I "," i ").replace(" I)"," i)").replace(" I="," i=").replace(" I.val"," i.val").replace("(carry I)","(carry i)").replace("sourcePacked I","sourcePacked i").replace("radix^I.val","radix^i.val")} := by\n'
  for a in range(0,n,step):
   u=min(a+step,n);l=u-a
   if u<n:
    text+=f'  by_cases hn{a} : i.val < {u}\n  · '
   else:text+='  '
   text+=f'''let j : Fin {l} := ⟨i.val-{a},by omega⟩
{('    ' if u<n else '  ')}have he : row{a:02d} j = i := by apply Fin.ext; change {a}+(i.val-{a})=i.val; omega
{('    ' if u<n else '  ')}simpa only [he] using {name}{a:02d} j
'''
 text+=proof
 (w/'src'/(m+'Split.lean')).write_text(text)
 (w/'logs'/(m+'Split.order')).write_text('\n'.join([base]+names+[m+'Split'])+'\n')
