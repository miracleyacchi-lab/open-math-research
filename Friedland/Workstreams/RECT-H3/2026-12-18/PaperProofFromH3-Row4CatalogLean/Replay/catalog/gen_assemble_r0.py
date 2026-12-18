#!/usr/bin/env python3
"""One receiver instantiation of the generic R0 assembly, no matrix replay."""
import json,sys
from pathlib import Path
z=json.load(open(sys.argv[1]))
assert (z['a'],z['b'],z['c'],z['rank'])==(17,76,147,798)
d=z['receivers'][0]
assert d['receiver']==0 and len(d['columns'])==54 and d['width']==30
assert len(d['bank_specs'])==21 and len(d['unit_slots'])==33
num=lambda l: '['+','.join(map(str,l))+']'
src="""import PairedCatalogAssemble190
import PairedCatalogBankBuild189
import Pilot1776147R0Bank
import PairedInputA17B76C147RawR0
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.InputA17B76C147.R0
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171 RectangularH3.SmallWide.Split172
open RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Split186.Pilot17_76_147_R0
noncomputable section

"""
src+=f"""def unitSeat (i : Fin 33) : Fin 54 := (#{num(d['unit_slots'])} : Array (Fin 54))[i.val]!
def bankSeat (i : Fin 21) : Fin 54 := (#{num(d['bank_slots'])} : Array (Fin 54))[i.val]!
def maskedTailNat (i : Fin 21) : ℕ := (#{num([x['tailIndex'] for x in d['bank_specs']])} : Array ℕ)[i.val]!
def middleDecode (s : Fin 54) : Fin 33 ⊕ Fin 21 :=
  (#{num(d['decode'])} : Array (Fin 33 ⊕ Fin 21))[s.val]!

theorem seat_readback (s : Fin 54) : Sum.elim unitSeat bankSeat (middleDecode s) = s := by
  fin_cases s <;> decide +kernel

def unitLabel (i : Fin 33) : List ℕ :=
  match i.val with
"""+''.join('  | '+str(i)+' => '+num(ls)+'\n' for i,ls in enumerate(d['unit_labels']))+"  | _ => []\n"
src+="""

abbrev frameR0 : MidFrames 76 mass := catalogFrames massFits massOverlap (0 : Fin 17)

private theorem unitOK (i : Fin 33) : UnitListOK 798 (start 0) (mass 0) 30 (unitLabel i) := by
  fin_cases i <;> constructor <;> decide +kernel

def unitBlockR0 : UnitBlock (I:=Fin 33) (b:=76) (lab roster (0 : Fin 17)) :=
  listedUnitBlock (lab roster 0) (label_readback 0) unitLabel unitOK

def donor (i : Fin 21) : Fin 17 :=
  ⟨owner i % 17,Nat.mod_lt _ (by decide)⟩

private theorem bankOKActual (i : Fin 21) :
    CatalogBankOK (r:=798) (b:=76) (M:=mass) (next:=next) (donor i) (0 : Fin 17) (spec i) := by
  have hm : mass (donor i) = donorMass i := by fin_cases i <;> decide +kernel
  have hs : mass (next (donor i)) = successorMass i := by fin_cases i <;> decide +kernel
  change BankOK 798 76 (mass (donor i)) (mass (next (donor i))) 46
    (mass (donor i)-(76-mass (next (donor i)))) (spec i)
  rw [hm,hs]
  exact bankOK i

private theorem receiver_start (i : Fin 21) : (spec i).receiverStart = start 0 := by
  fin_cases i <;> decide +kernel

private theorem successor_out (i : Fin 21) : next (donor i) ≠ 0 := by
  fin_cases i <;> decide +kernel

def catalogBankR0 (i : Fin 21) : CatalogBank roster next frameR0 (0 : Fin 17) :=
  catalogBankBuild (W:=coreWidth) (T:=tailWidth) roster massFits massOverlap (bankOKActual i)
    (tailFit (donor i)) (tailCap (donor i)) (successor_out i)
    (start 0) (label_readback 0) (receiver_start i)
    (receipt i) (receiptSize i) (receiptNodup i) (receiptBound i)

def middleR0 : CatalogMiddle roster next frameR0 (0 : Fin 17) (Fin 33) (Fin 21) (Fin 54) where
  unit := unitBlockR0
  bank := catalogBankR0
  decode := middleDecode

private theorem bankCutoff (i : Fin 21) : (spec i).cutoff = coreWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankDonorStart (i : Fin 21) : (spec i).donorStart = start (donor i) := by
  fin_cases i <;> decide +kernel

private theorem bankSuccessorStart (i : Fin 21) : (spec i).successorStart = start (next (donor i)) := by
  fin_cases i <;> decide +kernel

private theorem tailIndexFits (i : Fin 21) : maskedTailNat i < tailWidth (donor i) := by
  fin_cases i <;> decide +kernel

private theorem survivalCheck (i : Fin 21) :
    (spec i).survivors.all (fun k => decide (maskedTailNat i ≤ k)) = true := by
  fin_cases i <;> decide +kernel

private theorem maskPaint (i : Fin 21) : paint (donor i) (coreWidth (donor i) + maskedTailNat i) = 0 := by
  fin_cases i <;> decide +kernel

def maskR0 (i : Fin 21) : CatalogMaskTrace (middleR0.bank i) coreWidth tailWidth ink where
  room := massOverlap (donor i) (next (donor i))
  fit := tailFit (donor i)
  cutoff := bankCutoff i
  frame_eq := rfl
  tail_cap := tailBound (donor i)
  donor_eq := catalog_frozen_donor roster (bankOKActual i) _ (label_readback (donor i)) (bankDonorStart i)
  successor_eq := catalog_frozen_successor roster (bankOKActual i) _ (label_readback (next (donor i)))
    (bankSuccessorStart i)
  tailIndex := ⟨maskedTailNat i,tailIndexFits i⟩
  survives := catalog_survivors_ge (middleR0.bank i) _ (survivalCheck i)
  paints := Fin.ext (maskPaint i)

private theorem mask_ordered_eval_check (i : Fin 21) :
    ∀ k : Fin (spec i).survivors.length,
      (thirdLabels (bankSeat i))[(receipt i)[bankCanonicalIndex
        (X:=spec i) (.inl (.inr k))]!]! =
      start (donor i) + coreWidth (donor i) + maskedTailNat i := by
  fin_cases i <;> decide +kernel

theorem mask_forward_eval (s : Fin 54) (i : Fin 21) (h : middleR0.decode s = .inr i)
    (k : Fin (middleR0.bank i).spec.survivors.length) :
    (thirdData.labels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
      start (middleR0.bank i).donor + coreWidth (middleR0.bank i).donor
        + (maskR0 i).tailIndex.val := by
  have hseat := seat_readback s
  change middleDecode s = .inr i at h
  rw [h] at hseat
  change bankSeat i = s at hseat
  have ho := bankReceiptOrder_val (bankOKActual i) (receipt i)
    (receiptSize i) (receiptNodup i) (receiptBound i) (.inl (.inr k))
  change (thirdLabels s)[((middleR0.bank i).order (.inl (.inr k))).val]! =
    start (donor i) + coreWidth (donor i) + maskedTailNat i
  change ((middleR0.bank i).order (.inl (.inr k))).val = _ at ho
  rw [← hseat,ho]
  exact mask_ordered_eval_check i k

#print axioms maskR0
#print axioms mask_forward_eval
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147.R0
"""
print(src,end='')
