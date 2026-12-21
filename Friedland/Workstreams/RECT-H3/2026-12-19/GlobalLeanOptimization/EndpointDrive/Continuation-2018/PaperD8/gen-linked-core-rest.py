"""Generate only Q rows1–8, excluding frozen proof of row0."""
import json,numpy as np,re
from pathlib import Path
o=Path(__file__).resolve().parent
d=json.loads((o/'Linked15GF1009.json').read_text());q=np.array(d['quotient'])
H=np.load(o.parents[1]/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')['local_H']
C=np.hstack(H[d['core']]); A=q[1:]@C
assert np.all(A%1009==0)
s=(o/'D8LinkedCoreRow02018.lean').read_text()
s=s[s.index('namespace RectangularH3.D8Arm1552'):]
s='import D8LinkedCoreRow02018\n\n'+s
s=re.sub(r'def linkedQ2018 :[^\n]+\n[^\n]+\n\n','',s)
s=re.sub(r'private def quotientTable2018 :[^\n]+','private def quotientTable2018 : Array (Array Nat) := #['+
         ','.join('#['+','.join(map(str,row))+']' for row in A//1009)+']',s)
s=s.replace('private def quotient2018 (k : Fin 48) : Nat := quotientTable2018[k.val]! % 65536',
'''private def quotient2018 (r : Fin 8) (k : Fin 48) : Nat :=
  (quotientTable2018[r.val]!)[k.val]! % 65536''')
s=s.replace('private theorem check_pack2018 :','private theorem check_pack2018 (r : Fin 8) :')
s=s.replace('linkedQNat1920 0','linkedQNat1920 r.succ')
s=s.replace('List.ofFn quotient2018) := by decide +kernel','List.ofFn (quotient2018 r)) := by\n  fin_cases r <;> decide +kernel')
s=s.replace('theorem linked_first_core_row_zero2018 (j','theorem linked_rest_core_row_zero2018 (r : Fin 8) (j')
s=s.replace('(linkedQ2018 * linkedCore1920) 0 j','(linkedQ2018 * linkedCore1920) r.succ j')
s=s.replace('rep2018 (fun _ => 0) quotient2018 hb','rep2018 (fun _ => 0) (quotient2018 r) hb')
s=s.replace('quotient2018 k','quotient2018 r k')
s=s.replace('rw [check_pack2018]','rw [check_pack2018 r]')
s=s.replace('#print axioms linked_first_core_row_zero2018','''theorem linked_Q_core_zero2018 : linkedQ2018 * linkedCore1920 = 0 := by
  ext i j
  change (linkedQ2018 * linkedCore1920) i j = 0
  refine Fin.cases ?_ (fun r => linked_rest_core_row_zero2018 r j) i
  exact linked_first_core_row_zero2018 j

#print axioms linked_rest_core_row_zero2018
#print axioms linked_Q_core_zero2018''')
(o/'D8LinkedCoreRest2018.lean').write_text(s)
