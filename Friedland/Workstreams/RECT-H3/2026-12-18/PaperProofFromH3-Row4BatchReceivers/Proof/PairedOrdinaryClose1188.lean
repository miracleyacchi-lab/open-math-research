import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical1188
import PairedOrdinaryMiddle1188
import PairedOrdinaryComboRows1188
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
private theorem ordinary1_unit_receipt (i : Fin 28) :
    rawReceipt1 (midUnitSlots1 i)=(unit1MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary1_unit_tag (i : Fin 28) (j : Fin 28) :
    rawMiddle1 (midUnitSlots1 i) j=some (midUnit1.labels i j) := by
  have hjL : j.val<(unit1MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit1OK i).length_eq.symm
  have hjR : j.val<(rawReceipt1 (midUnitSlots1 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck1 (midUnitSlots1 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary1_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 1 rawReceipt1 labels1 rawCheck1 (midUnitSlots1 i) j=
      some (unit1MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle1 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit1OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary1_bank_tag (i : Fin 17) :
    ∀ u : BankIndex (bank1 i), rawMiddle1 (bankSlots1 i) (bank1Order i u) =
      bankRawLabel (bank1OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary1_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle1 s j=some l) :
    middleRows1 x s j = middleRaw x l := by
  have hs := middle1_slot_readback s
  cases hi : decodeMiddle1 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots1 i = s at hs
    have he := ordinary1_unit_tag i j
    rw [hs,h] at he
    rw [middleRows1,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots1 i = s at hs
    have hh := ordinary1_bank_tag i ((bank1Order i).symm j)
    rw [(bank1Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows1,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary1_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 1) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle1 s j=none) :
    box (axis (1:Fin 16)) (middleRows1 x s j) (z (mark1 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle1_slot_readback s
  cases hi : decodeMiddle1 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots1 i = s at hs
    have he := ordinary1_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots1 i = s at hs
    have hh := ordinary1_bank_tag i ((bank1Order i).symm j)
    rw [(bank1Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank1Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows1_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver1 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (1 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 1)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark1 (data1.slot (by decide +kernel)) incomingFits
    (data1.mark_exterior checks1 roster (by intro u j; rfl))
    (data1.mark_fits checks1 (by decide +kernel))
    middleMatrix1 middleRows1 middle1_local
    (fun x _ => middleRows1_project x) rawMiddle1 ordinary1_readback
    (fun x z hx s j l h => raw_origin1 (middleRaw x) z (middleChart roster (midFramesFor188 1) x)
      hx.1 hx.2 s j h) ordinary1_combo

#print axioms ordinary_receiver1
end
end RectangularH3.SmallWide.Paired186.Ordinary
