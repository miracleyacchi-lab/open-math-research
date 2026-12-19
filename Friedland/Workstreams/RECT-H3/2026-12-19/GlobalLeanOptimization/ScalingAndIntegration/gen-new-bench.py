import pathlib,sys
here=pathlib.Path(__file__).resolve().parent
a0,b0,c0=map(int,sys.argv[3:6])
s=(here/'reproduce_centered_receipts.py').read_text().split('with (OUT/')[0]
s=s.replace('a,b,c=25,77,159','a,b,c='+str((a0,b0,c0))).replace('assert r==1182','').replace('prefix+(d[i]-j+l)*v','prefix+max(d[i]-j+l,0)*v')
exec(s)
from collections import Counter
F["check"](a,b,c-a-b+2,hashlib.sha256(),Counter())
tag=f'B{a}_{b}_{c}'
b0=(here/'CenteredRawArithmeticBase.lean').read_text().split('def pa :')[0]
b0=b0.replace('import CenteredOverlapReceiptAudit','import CenteredCacheAudit').replace('ArithmeticAudit',tag)
# Only replace tokens in fixed generic section; regenerate concrete arrays.
import re
b0=re.sub(r'^def literal(?:Tail|Mask).*\n','',b0,flags=re.M)
nums={'25':str(a),'24':str(a-1),'1182':str(r),'159':str(c),'77':str(b)}
b0=re.sub(r'\b(25|24|1182|159|77)\b',lambda m:nums[m[0]],b0)
defs=''
for n,j in [('literalTail',2),('literalMask',3)]:
 defs+=f'def {n} (i : Fin {a}) : Nat := ({arr([rec[j] for rec in recs])} : Array Nat)[i.val]!\n'
b0=b0.replace('def auditRawPick',defs+'\ndef auditRawPick')
for n,xs in [('pa',pa),('pi',pi),('qa',qa),('qi',qi),
 ('wa',[[d[(g-2)%a]+1-x for x in sec((g-2)%a)] for g in range(a)]),
 ('za',[[1+x for x in sec((g-3)%a)] for g in range(a)])]:
 b0+=f'def {n} : Array (Array Nat) := {arr(xs)}\n'
tail=(here/'CenteredRawArithmeticBase.lean').read_text().split('def permAt')[1].split('\n\nend')[0]
tail=re.sub(r'\b25\b',str(a),tail)
b0+='\ndef permAt'+tail
b0+=f'''
def wc (g : Fin {a}) (i : Fin (size (gpri g))) : Nat := wa[g.val]![i.val]!
def zc (g : Fin {a}) (i : Fin (size (gsec g))) : Nat := za[g.val]![i.val]!
def rowPassCached (g : Fin {a}) : Bool :=
  overlapReceiptCheck (wc g) (zc g) (permAt pa g) (permAt pi g)
    (permAt qa g) (permAt qi g) (slots g) (cap g)
def demandCached (g : Fin {a}) : Prop :=
    (slots g) * (cap g) - ({r}-size g-size (gpre g)) ≤
      (List.ofFn (fun v => wc g v - 1)).sum +
      (List.ofFn (fun v => zc g v - 1)).sum
instance (g : Fin {a}) : Decidable (demandCached g) := by unfold demandCached; infer_instance
theorem demand_of_cache (g : Fin {a}) (h : demandCached g)
    (hw : cachedAgreement (w g) (wc g)) (hz : cachedAgreement (z g) (zc g)) :
    demand g := by
  unfold demand demandCached at *
  rw [eq_of_cachedAgreement _ _ hw, eq_of_cachedAgreement _ _ hz]
  exact h
end RectangularH3.Centered.{tag}
'''
(here/f'{tag}.lean').write_text(b0)
for k in [0,a//2,a-1]:
 for m in ['Old','New']:
  fin=f'def g : Fin {a} := ⟨{k},by decide⟩'
  s=f'''import {tag}
namespace RectangularH3.Centered.{tag}
open Histogram
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
{fin}
'''
  if m=='Old':
   s+='''
theorem capOK : rowPass g = true := by decide +kernel
theorem demandOK : demand g := by decide +kernel
'''
  else:
   s+='''
private theorem wcOK : cachedAgreement (w g) (wc g) := by decide +kernel
private theorem zcOK : cachedAgreement (z g) (zc g) := by decide +kernel
private theorem capCacheOK : rowPassCached g = true := by decide +kernel
private theorem demandCacheOK : demandCached g := by decide +kernel
theorem capOK : rowPass g = true := by
  unfold rowPass
  rw [eq_of_cachedAgreement _ _ wcOK, eq_of_cachedAgreement _ _ zcOK]
  exact capCacheOK
theorem demandOK : demand g := demand_of_cache g demandCacheOK wcOK zcOK
'''
  s+=f'\n#print axioms capOK\n#print axioms demandOK\nend RectangularH3.Centered.{tag}\n'
  (here/f'{tag}{m}{k:02}.lean').write_text(s)
