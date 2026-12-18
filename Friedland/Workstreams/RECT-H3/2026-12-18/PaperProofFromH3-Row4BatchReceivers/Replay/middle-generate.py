import json,sys,hashlib
from pathlib import Path
sys.path.insert(0,'/tmp/h3-paired187/middle')
from batch_inputs import lean_data,split_receipt
p=Path('/tmp/h3-paired-general186/middle')
raw=(p/'PairedOrdinary186.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='28eff2d8a381e4a993a6ba113bfe2dd3d12e1d1cfbed30defff0d09971ad54fd'
df=json.loads(raw); l=json.loads((p/'OrdinaryBankLedger186.json').read_text())
g=int(sys.argv[1]); assert 1<=g<=15
z=split_receipt(df,l,g)
bs=z['bank_specs']; m=df['owner_counts'][g]; c=z['width']; n=len(z['decode']);B=len(bs);U=len(z['unit_slots']); a=sum(df['owner_counts'][:g])
starts=[sum(df['owner_counts'][:h]) for h in range(16)]
donors=[starts.index(k['starts'][0]) for k in bs]
assert all(d['starts'][1]==starts[(i+1)%16] and d['t']==m and d['m']==df['owner_counts'][i] and d['s']==df['owner_counts'][(i+1)%16] for d,i in zip(bs,donors))
s=f'''import PairedOrdinaryFrames188
import SplitOrdinaryReceiptOrder186
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

'''
s+=lean_data(df,l,g)
s+=f'''
def ownMiddle{g} : Fin {m} ↪ Fin 689 := lab roster {g}

theorem ownMiddle{g}_val (i : Fin {m}) : (ownMiddle{g} i).val={a}+i.val := rfl

set_option maxHeartbeats 1500000 in
theorem unit{g}OK (i : Fin {U}) : UnitListOK 689 {a} {m} {c} (unit{g}MiddleLabels i) := by
  fin_cases i <;> constructor <;> decide +kernel

def midUnit{g} : UnitBlock (I:=Fin {U}) (b:=71) ownMiddle{g} :=
  listedUnitBlock ownMiddle{g} ownMiddle{g}_val unit{g}MiddleLabels unit{g}OK

def bank{g}Donor (i : Fin {B}) : Fin 16 :=
  (#[{','.join(map(str,donors))}] : Array (Fin 16))[i.val]!

abbrev bank{g}Owner (i : Fin {B}) := mass (bank{g}Donor i)
abbrev bank{g}Succ (i : Fin {B}) := mass (next (bank{g}Donor i))
abbrev bank{g}Free (i : Fin {B}) := bank{g}Owner i - (71-bank{g}Succ i)

set_option maxHeartbeats 2000000 in
theorem bank{g}OK (i : Fin {B}) : BankOK 689 71 (bank{g}Owner i) (bank{g}Succ i) {m}
    (bank{g}Free i) (bank{g} i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem bank{g}ReceiptSize (i : Fin {B}) : (bank{g}ReceiptOrder i).length={c} := by
  fin_cases i <;> decide +kernel

theorem bank{g}ReceiptNodup (i : Fin {B}) : (bank{g}ReceiptOrder i).Nodup := by
  fin_cases i <;> decide +kernel

theorem bank{g}ReceiptBound (i : Fin {B}) :
    (bank{g}ReceiptOrder i).all (fun j => j<{c})=true := by
  fin_cases i <;> decide +kernel

def bank{g}Order (i : Fin {B}) : BankIndex (bank{g} i) ≃ Fin {c} :=
  (bankEquiv (bank{g}OK i)).trans (receiptOrderEquiv (bank{g}ReceiptOrder i)
    (bank{g}ReceiptSize i) (bank{g}ReceiptNodup i) (bank{g}ReceiptBound i))

abbrev bank{g}S (i : Fin {B}) := midFramesFor188 {g} (next (bank{g}Donor i))

def bank{g}E (i : Fin {B}) :
    Fin (71-bank{g}Succ i) ⊕ Fin (bank{g}Free i) ≃ Fin (bank{g}Owner i) :=
  finSumFinEquiv.trans (finCongr (bank{g}OK i).width)

theorem bank{g}Disj (i : Fin {B}) :
    ∀ j k, outPart (bank{g}S i) j ≠ outPart (midFramesFor188 {g} {g}) k :=
  midFramesFor188_disjoint {g} (next (bank{g}Donor i)) (by fin_cases i <;> decide +kernel)

theorem bank{g}_owner (i : Fin {B}) :
    (frozenLabels (bank{g}OK i)).receiver=ownMiddle{g} := by
  fin_cases i <;> rfl

theorem bank{g}_donor (i : Fin {B}) :
    (frozenLabels (bank{g}OK i)).donor=lab roster (bank{g}Donor i) := by
  fin_cases i <;> rfl

theorem bank{g}_successor (i : Fin {B}) :
    (frozenLabels (bank{g}OK i)).successor=lab roster (next (bank{g}Donor i)) := by
  fin_cases i <;> rfl

theorem bank{g}_core (i : Fin {B}) :
    (bank{g} i).cutoff=coreWidth (bank{g}Donor i) := by
  fin_cases i <;> rfl

abbrev middleD{g} : Fin {m} ⊕ Fin {c} ≃ Fin 71 := midFramesFor188 {g} {g}

def middleMatrix{g} (i : Fin {n}) :
    Matrix (Fin {c}) (Fin {c}) (MvPolynomial (RawVar 689 71) ℂ) :=
  Sum.elim (unitPoly midUnit{g} middleD{g})
    (fun j => bankMatrix (bank{g}OK j) (bank{g}S j) middleD{g} (bank{g}E j)
      (bank{g}Order j)) (decodeMiddle{g} i)

theorem middle{g}_local (i : Fin {n}) :
    ∃ p : RawVar 689 71→ℂ, Function.Surjective
      (((middleMatrix{g} i).map (eval p)).mulVec) := by
  cases h : decodeMiddle{g} i with
  | inl j =>
    simpa only [middleMatrix{g},h,Sum.elim_inl] using unitPoly_local midUnit{g} middleD{g} j
  | inr j =>
    obtain ⟨p,hp⟩ := bank_matrix_local (bank{g}OK j) (bank{g}S j) middleD{g}
      (bank{g}E j) (bank{g}Order j) (bank{g}Disj j)
    refine ⟨p,?_⟩
    rw [middleMatrix{g},h,Sum.elim_inr, hp]
    exact fun v => ⟨v,Matrix.one_mulVec v⟩

def middleRows{g} (x : RawVar 689 71 → ℂ) (s : Fin {n}) (j : Fin {c}) : Coords 71 :=
  Sum.elim (fun i => middleRaw x (midUnit{g}.labels i j))
    (fun i k => eval x (nestedRow (frozenLabels (bank{g}OK i))
      (bank{g}S i) (bank{g}E i)
      (unitsEmb (bank{g}OK i)) (survivorsEmb (bank{g}OK i)) (bank{g} i).cutoff
      ((bank{g}Order i).symm j) k)) (decodeMiddle{g} s)

theorem middleRows{g}_project (x : RawVar 689 71 → ℂ) (s : Fin {n}) (j : Fin {c}) :
    vecMul (middleRows{g} x s j) (middleChart roster (midFramesFor188 {g}) x {g}) =
      ((middleMatrix{g} s).map (eval x)).col j := by
  rw [middleChart,middlePoly]
  cases hi : decodeMiddle{g} s with
  | inl i =>
    simp only [middleRows{g},middleMatrix{g},hi,Sum.elim_inl]
    exact (unitPoly_col midUnit{g} middleD{g} i x j).symm
  | inr i =>
    simp only [middleRows{g},middleMatrix{g},hi,Sum.elim_inr]
    have hh := bank_column_readback (bank{g}OK i) (bank{g}S i) middleD{g}
      (bank{g}E i) (bank{g}Order i) x j
    dsimp only at hh
    rw [bank{g}_owner] at hh
    have hm : (markRows (b:=71) ownMiddle{g}).map (eval x) =
        labels (middleRaw x) ownMiddle{g} := by
      funext i k
      change eval x (rawPoly (ownMiddle{g} i) k) = x (ownMiddle{g} i,k)
      simp only [rawPoly,eval_X]
    change vecMul _ ((polyHead (s:={m}) (b:=71) middleD{g} (markRows ownMiddle{g})).map (eval x)) = _
    rw [eval_polyHead,hm]
    exact hh

#print axioms middle{g}_local
#print axioms middleRows{g}_project
end
end RectangularH3.SmallWide.Paired186.Ordinary
'''
Path(f'PairedOrdinaryMiddle{g}188.lean').write_text(s)
