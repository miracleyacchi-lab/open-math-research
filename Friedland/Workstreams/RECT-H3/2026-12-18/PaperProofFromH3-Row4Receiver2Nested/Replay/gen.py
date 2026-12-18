import json
from pathlib import Path
data=json.loads(Path('/tmp/h3-split-r2-nested-third170/Receipt.json').read_text())
u=[0,1,2,3,4,5,6,7,8,9,10,11,18,24,25,26,27,28,29,30,31,33,34,35,36,37,38]
n=[s['seat'] for s in data['seats']]
def ls(x):return '['+','.join(map(str,x))+']'
def ar(x):return '#'+ls(x)
def fi(i):return '%d'%i
dec=[]
for slot in range(39):
 if slot in u:dec.append('.inl '+fi(u.index(slot)))
 else:dec.append('.inr '+fi(n.index(slot)))
src='''import SplitReceiver2NestedThird170

namespace RectangularH3.SmallWide.Split169
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163

def r2SlotDecode (s : Fin 39) : Fin 27 ⊕ Fin 12 :=
  ( #ARRAY : Array (Fin 27 ⊕ Fin 12))[s.val]!

def r2SlotEncode : Fin 27 ⊕ Fin 12 → Fin 39 := Sum.elim r2UnitSlots r2NestedSlots

theorem r2_decode_unit (s : Fin 27) : r2SlotDecode (r2UnitSlots s)=.inl s := by
  fin_cases s <;> decide +kernel

theorem r2_decode_nested (s : Fin 12) : r2SlotDecode (r2NestedSlots s)=.inr s := by
  fin_cases s <;> decide +kernel

theorem r2_encode_decode (s : Fin 39) : r2SlotEncode (r2SlotDecode s)=s := by
  fin_cases s <;> decide +kernel

def r2SlotsEquiv : (Fin 27 ⊕ Fin 12) ≃ Fin 39 where
  toFun := r2SlotEncode
  invFun := r2SlotDecode
  left_inv := by rintro (s|s); exact r2_decode_unit s; exact r2_decode_nested s
  right_inv := r2_encode_decode

/-- Canonical column order used here: nested pure earlier, nested ordinary,
nested combinations, other ticket ordinary then pure, and completion last.
A later literal rank chart may use another order and must give its permutation. -/
'''.replace('#ARRAY',ar(dec))
fwd=[]; rev=[]; th=[]; mid=[]; recv_mid=[]
for s in data['seats']:
 rows=s['rows']
 c=next(i for i,t in enumerate(s['tickets']) if t['combination'] is not None)
 ids=[i for kind in ('pure','ordinary','combination') for i,r in enumerate(rows) if r['kind']==kind and r.get('ticket')==c]
 ids+= [i for rKind in ('ordinary','pure') for i,r in enumerate(rows) if r['kind']==rKind and r.get('ticket') not in (None,c)]
 ids+= [i for i,r in enumerate(rows) if r['kind']=='completion']
 assert sorted(ids)==list(range(27))
 fwd.append(ids);rev.append([ids.index(i) for i in range(27)])
 th.append([rows[i]['third'] for i in ids])
 mid.append([('none' if rows[i]['mid'] is None else 'some '+str(rows[i]['mid'])) for i in ids])
 recv_mid.append([('none' if r['mid'] is None else 'some '+str(r['mid'])) for r in rows])
def mat(name,typ,table,fx=False):
 global src
 src+=f'def {name} (s : Fin 12) (j : Fin 27) : {typ} :=\n  let A : Array (Array {typ if typ=="ℕ" else "("+typ+")"}) := '+ar([ar(r) for r in table])+'\n  (A[s.val]!)[j.val]!\n\n'
mat('r2CanonicalIndex','Fin 27',fwd)
mat('r2ReceiptIndex','Fin 27',rev)
mat('r2CanonicalThirdLiteral','ℕ',th)
mat('r2CanonicalMiddleLiteral','Option ℕ',mid)
mat('r2ReceiptMiddleLiteral','Option ℕ',recv_mid)
src+='''
set_option maxHeartbeats 3000000 in
theorem r2_column_inverse1 (s : Fin 12) :
    ∀ j : Fin 27, r2ReceiptIndex s (r2CanonicalIndex s j)=j := by
  fin_cases s <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem r2_column_inverse2 (s : Fin 12) :
    ∀ j : Fin 27, r2CanonicalIndex s (r2ReceiptIndex s j)=j := by
  fin_cases s <;> decide +kernel

def r2ColumnEquiv (s : Fin 12) : Fin 27 ≃ Fin 27 where
  toFun := r2CanonicalIndex s
  invFun := r2ReceiptIndex s
  left_inv := r2_column_inverse1 s
  right_inv := r2_column_inverse2 s

set_option maxHeartbeats 3000000 in
theorem r2_column_receipt_exact (s : Fin 12) :
    ∀ j : Fin 27,
      r2ReceiptMiddleLiteral s (r2CanonicalIndex s j)=r2CanonicalMiddleLiteral s j ∧
      (r2NestedThirdReceipt s)[(r2CanonicalIndex s j).val]!=r2CanonicalThirdLiteral s j := by
  fin_cases s <;> decide +kernel

def r2CanonicalThird (s : Fin 12) (j : Fin 27) : Fin 593 :=
  r2NestedThird s (r2ColumnEquiv s j)

theorem r2_canonical_third_exact (s : Fin 12) (j : Fin 27) :
    (r2CanonicalThird s j).val=r2CanonicalThirdLiteral s j :=
  (r2_nested_third_mark_receipt s _).trans (r2_column_receipt_exact s j).2

theorem r2_canonical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (h : ∀ t : Exterior roster next 2, vecMul (z t.val) G=axis (thirdAssigned 2 t.val))
    (s : Fin 12) (j : Fin 27) :
    vecMul (z (r2CanonicalThird s j)) G=axis (r2NestedSlots s) :=
  r2_nested_third_of_full z G h s _

#print axioms r2SlotsEquiv
#print axioms r2_column_receipt_exact
#print axioms r2_canonical_third_of_full
end RectangularH3.SmallWide.Split169
'''
src=src.replace('.val]!=','.val]! =')
Path('SplitR2Reindex172.lean').write_text(src)
