from pathlib import Path
import hashlib,json,sys
g=int(sys.argv[1]) if len(sys.argv)>1 else 1
receipt=Path('/tmp/h3-paired-general186/middle/PairedOrdinary186.json').read_bytes()
assert hashlib.sha256(receipt).hexdigest()=='28eff2d8a381e4a993a6ba113bfe2dd3d12e1d1cfbed30defff0d09971ad54fd'
D=json.loads(receipt)
ledger=Path('/tmp/h3-paired-general186/middle/OrdinaryBankLedger186.json').read_bytes()
assert hashlib.sha256(ledger).hexdigest()=='de245ca567054f65a5415f349d7431c6b9585f2f2e05aa9e0c245af1a6debaf1'
L=json.loads(ledger)
L=sorted([q for q in L if q['g']==g],key=lambda q:q['slot'])
ns=len(D['receivers'][g]['slots'])
width=D['receivers'][g]['K']
t=[]
for b in L:
 s=D['receivers'][g]['slots'][b['slot']]
 [ticket]=[x for x in s['tickets'] if x['combination']]
 tt=ticket['eval']-b['starts'][0]-b['w']
 assert len(ticket['combination']['earlier'])==tt
 assert all(tt<=j<b['d'] for j in b['v'])
 assert b['d']+71-b['s']==b['m']
 third=list(s['completion'])
 for item in s['tickets']:
   comb=item['combination']
   third.extend([item['eval']]*(1+len(item['pure'])+(comb['dimension'] if comb else 0)))
 assert len(third)==width and sorted(b['order'])==list(range(width))
 for j in range(len(b['v'])):
   assert third[b['order'][len(b['u'])+j]]==ticket['eval']
 t.append(tt)
source=f'''import PairedComboPhysical188
import PairedBankRaw187
import PairedOrdinaryMiddle{g}188
import PairedOrdinaryThird{g}187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

private def combo{g}TailIndex (i : Fin {len(L)}) : ℕ :=
  (#[{','.join(map(str,t))}] : Array ℕ)[i.val]!

private def combo{g}Band (i : Fin {len(L)}) : TailBand 71 mass next coreWidth tailWidth :=
  ⟨bank{g}Donor i,mass (bank{g}Donor i) - (71-mass (next (bank{g}Donor i))),
    by fin_cases i <;> decide,by fin_cases i <;> decide,by fin_cases i <;> decide⟩

private theorem combo{g}_aligned (i : Fin {len(L)}) :
    TailAligned (combo{g}Band i) (bank{g}E i) := by
  fin_cases i <;> intro j _hj <;> rfl

private theorem combo{g}_tail_bound (i : Fin {len(L)}) :
    combo{g}TailIndex i < tailWidth (bank{g}Donor i) := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo{g}_survival (i : Fin {len(L)}) (j : Fin (bank{g} i).survivors.length) :
    combo{g}TailIndex i ≤ (survivorsEmb (bank{g}OK i) j).val := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3500000 in
private theorem combo{g}_exact_mark (i : Fin {len(L)}) (j : Fin (bank{g} i).survivors.length) :
    (Paired187.Ordinary.mark{g} (bankSlots{g} i) (bank{g}Order i (.inl (.inr j)))).val =
      start (bank{g}Donor i)+coreWidth (bank{g}Donor i)+combo{g}TailIndex i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem combo{g}_receives (i : Fin {len(L)}) :
    ink (bank{g}Donor i) (tailEval (combo{g}Band i) ⟨combo{g}TailIndex i,combo{g}_tail_bound i⟩)={g} := by
  fin_cases i <;> decide +kernel

/-- Actual mixed-seat survivor in exact forward archive column order. -/
theorem ordinary_combo_bank{g}_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 {g}) x)
    (i : Fin {len(L)}) (j : Fin (bank{g} i).survivors.length) :
    box (axis ({g}:Fin 16))
      (fun k => eval x (nestedRow (frozenLabels (bank{g}OK i))
         (bank{g}S i) (bank{g}E i) (unitsEmb (bank{g}OK i)) (survivorsEmb (bank{g}OK i)) (bank{g} i).cutoff
         (.inl (.inr j)) k))
      (z (Paired187.Ordinary.mark{g} (bankSlots{g} i) (bank{g}Order i (.inl (.inr j))))) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  rw [bank{g}_core]
  exact combo_from_labels188 (midFramesFor188 {g}) {g} (combo{g}Band i)
    (by fin_cases i <;> decide)
    (frozenLabels (bank{g}OK i)) (bank{g}_donor i) (bank{g}_successor i)
    (bank{g}S i) rfl (bank{g}E i) (combo{g}_aligned i)
    (unitsEmb (bank{g}OK i)) (survivorsEmb (bank{g}OK i)) x z hx _ j
    ⟨combo{g}TailIndex i,combo{g}_tail_bound i⟩ (combo{g}_survival i j)
    (combo{g}_exact_mark i j) (combo{g}_receives i)

/-- Read the same survivor from the rank matrix's inverse receipt permutation. -/
theorem middleRows{g}_bank_combo_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 {g}) x)
    (s : Fin {ns}) (i : Fin {len(L)}) (hi : decodeMiddle{g} s = .inr i) (j : Fin {width})
    (k : Fin (bank{g} i).survivors.length)
    (hk : (bank{g}Order i).symm j = .inl (.inr k)) :
    box (axis ({g}:Fin 16)) (middleRows{g} x s j) (z (Paired187.Ordinary.mark{g} s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle{g}_slot_readback s
  rw [hi] at hs
  change bankSlots{g} i = s at hs
  have h := ordinary_combo_bank{g}_origin x z hx i k
  have hj : bank{g}Order i (.inl (.inr k)) = j := by
    rw [← hk,(bank{g}Order i).apply_symm_apply]
  rw [hs,hj] at h
  rw [middleRows{g},hi,Sum.elim_inr,hk]
  exact h

#print axioms middleRows{g}_bank_combo_origin
theorem middleRows{g}_bank_combo_of_none_origin
    (x : RawVar 689 71 → ℂ) (z : ListOf 689 131) (hx : ChartsAt roster next (midFramesFor188 {g}) x)
    (s : Fin {ns}) (i : Fin {len(L)}) (hi : decodeMiddle{g} s = .inr i) (j : Fin {width})
    (hn : bankRawLabel (bank{g}OK i) ((bank{g}Order i).symm j) = none) :
    box (axis ({g}:Fin 16)) (middleRows{g} x s j) (z (Paired187.Ordinary.mark{g} s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  generalize hk : (bank{g}Order i).symm j = k at hn
  rcases k with (k|k)|(k|k)
  · simp [bankRawLabel] at hn
  · exact middleRows{g}_bank_combo_origin x z hx s i hi j k hk
  · simp [bankRawLabel] at hn
  · simp [bankRawLabel] at hn

#print axioms middleRows{g}_bank_combo_of_none_origin
#print axioms ordinary_combo_bank{g}_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
'''
Path(f'PairedOrdinaryComboRows{g}188.lean').write_text(source)

print(f'receiver={g}: {len(L)} banks, {sum(len(b["v"]) for b in L)} combination columns')
