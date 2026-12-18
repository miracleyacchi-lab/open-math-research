import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical5188
import PairedOrdinaryMiddle5188
import PairedOrdinaryComboRows5188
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
private theorem ordinary5_unit_receipt (i : Fin 30) :
    rawReceipt5 (midUnitSlots5 i)=(unit5MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary5_unit_tag (i : Fin 30) (j : Fin 28) :
    rawMiddle5 (midUnitSlots5 i) j=some (midUnit5.labels i j) := by
  have hjL : j.val<(unit5MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit5OK i).length_eq.symm
  have hjR : j.val<(rawReceipt5 (midUnitSlots5 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck5 (midUnitSlots5 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary5_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 5 rawReceipt5 labels5 rawCheck5 (midUnitSlots5 i) j=
      some (unit5MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle5 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit5OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary5_bank_tag (i : Fin 15) :
    ∀ u : BankIndex (bank5 i), rawMiddle5 (bankSlots5 i) (bank5Order i u) =
      bankRawLabel (bank5OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary5_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle5 s j=some l) :
    middleRows5 x s j = middleRaw x l := by
  have hs := middle5_slot_readback s
  cases hi : decodeMiddle5 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots5 i = s at hs
    have he := ordinary5_unit_tag i j
    rw [hs,h] at he
    rw [middleRows5,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots5 i = s at hs
    have hh := ordinary5_bank_tag i ((bank5Order i).symm j)
    rw [(bank5Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows5,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary5_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 5) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle5 s j=none) :
    box (axis (5:Fin 16)) (middleRows5 x s j) (z (mark5 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle5_slot_readback s
  cases hi : decodeMiddle5 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots5 i = s at hs
    have he := ordinary5_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots5 i = s at hs
    have hh := ordinary5_bank_tag i ((bank5Order i).symm j)
    rw [(bank5Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank5Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows5_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver5 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (5 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 5)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark5 (data5.slot (by decide +kernel)) incomingFits
    (data5.mark_exterior checks5 roster (by intro u j; rfl))
    (data5.mark_fits checks5 (by decide +kernel))
    middleMatrix5 middleRows5 middle5_local
    (fun x _ => middleRows5_project x) rawMiddle5 ordinary5_readback
    (fun x z hx s j l h => raw_origin5 (middleRaw x) z (middleChart roster (midFramesFor188 5) x)
      hx.1 hx.2 s j h) ordinary5_combo

#print axioms ordinary_receiver5
end
end RectangularH3.SmallWide.Paired186.Ordinary
