import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical2188
import PairedOrdinaryMiddle2188
import PairedOrdinaryComboRows2188
import PairedBankRaw187
import PairedOrdinaryFrames0187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Paired187.Ordinary
noncomputable section

set_option maxHeartbeats 1500000 in
private theorem ordinary2_unit_receipt (i : Fin 30) :
    rawReceipt2 (midUnitSlots2 i)=(unit2MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary2_unit_tag (i : Fin 30) (j : Fin 28) :
    rawMiddle2 (midUnitSlots2 i) j=some (midUnit2.labels i j) := by
  have hjL : j.val<(unit2MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit2OK i).length_eq.symm
  have hjR : j.val<(rawReceipt2 (midUnitSlots2 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck2 (midUnitSlots2 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary2_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 2 rawReceipt2 labels2 rawCheck2 (midUnitSlots2 i) j=
      some (unit2MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle2 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit2OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary2_bank_tag (i : Fin 15) :
    ∀ u : BankIndex (bank2 i), rawMiddle2 (bankSlots2 i) (bank2Order i u) =
      bankRawLabel (bank2OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary2_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle2 s j=some l) :
    middleRows2 x s j = middleRaw x l := by
  have hs := middle2_slot_readback s
  cases hi : decodeMiddle2 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots2 i = s at hs
    have he := ordinary2_unit_tag i j
    rw [hs,h] at he
    rw [middleRows2,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots2 i = s at hs
    have hh := ordinary2_bank_tag i ((bank2Order i).symm j)
    rw [(bank2Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows2,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary2_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 2) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle2 s j=none) :
    box (axis (2:Fin 16)) (middleRows2 x s j) (z (mark2 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle2_slot_readback s
  cases hi : decodeMiddle2 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots2 i = s at hs
    have he := ordinary2_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots2 i = s at hs
    have hh := ordinary2_bank_tag i ((bank2Order i).symm j)
    rw [(bank2Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank2Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows2_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver2 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (2 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 2)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark2 (data2.slot (by decide +kernel)) incomingFits
    (data2.mark_exterior checks2 roster (by intro u j; rfl))
    (data2.mark_fits checks2 (by decide +kernel))
    middleMatrix2 middleRows2 middle2_local
    (fun x _ => middleRows2_project x) rawMiddle2 ordinary2_readback
    (fun x z hx s j l h => raw_origin2 (middleRaw x) z (middleChart roster (midFramesFor188 2) x)
      hx.1 hx.2 s j h) ordinary2_combo

#print axioms ordinary_receiver2
end
end RectangularH3.SmallWide.Paired186.Ordinary
