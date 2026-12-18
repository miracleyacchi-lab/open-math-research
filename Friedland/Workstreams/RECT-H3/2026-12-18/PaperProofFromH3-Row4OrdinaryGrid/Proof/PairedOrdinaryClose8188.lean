import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical8188
import PairedOrdinaryMiddle8188
import PairedOrdinaryComboRows8188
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
private theorem ordinary8_unit_receipt (i : Fin 30) :
    rawReceipt8 (midUnitSlots8 i)=(unit8MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary8_unit_tag (i : Fin 30) (j : Fin 28) :
    rawMiddle8 (midUnitSlots8 i) j=some (midUnit8.labels i j) := by
  have hjL : j.val<(unit8MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit8OK i).length_eq.symm
  have hjR : j.val<(rawReceipt8 (midUnitSlots8 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck8 (midUnitSlots8 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary8_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 8 rawReceipt8 labels8 rawCheck8 (midUnitSlots8 i) j=
      some (unit8MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle8 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit8OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary8_bank_tag (i : Fin 15) :
    ∀ u : BankIndex (bank8 i), rawMiddle8 (bankSlots8 i) (bank8Order i u) =
      bankRawLabel (bank8OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary8_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle8 s j=some l) :
    middleRows8 x s j = middleRaw x l := by
  have hs := middle8_slot_readback s
  cases hi : decodeMiddle8 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots8 i = s at hs
    have he := ordinary8_unit_tag i j
    rw [hs,h] at he
    rw [middleRows8,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots8 i = s at hs
    have hh := ordinary8_bank_tag i ((bank8Order i).symm j)
    rw [(bank8Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows8,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary8_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 8) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle8 s j=none) :
    box (axis (8:Fin 16)) (middleRows8 x s j) (z (mark8 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle8_slot_readback s
  cases hi : decodeMiddle8 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots8 i = s at hs
    have he := ordinary8_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots8 i = s at hs
    have hh := ordinary8_bank_tag i ((bank8Order i).symm j)
    rw [(bank8Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank8Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows8_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver8 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (8 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 8)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark8 (data8.slot (by decide +kernel)) incomingFits
    (data8.mark_exterior checks8 roster (by intro u j; rfl))
    (data8.mark_fits checks8 (by decide +kernel))
    middleMatrix8 middleRows8 middle8_local
    (fun x _ => middleRows8_project x) rawMiddle8 ordinary8_readback
    (fun x z hx s j l h => raw_origin8 (middleRaw x) z (middleChart roster (midFramesFor188 8) x)
      hx.1 hx.2 s j h) ordinary8_combo

#print axioms ordinary_receiver8
end
end RectangularH3.SmallWide.Paired186.Ordinary
