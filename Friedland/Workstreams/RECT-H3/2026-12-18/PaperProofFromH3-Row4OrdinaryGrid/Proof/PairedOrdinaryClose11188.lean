import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical11188
import PairedOrdinaryMiddle11188
import PairedOrdinaryComboRows11188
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
private theorem ordinary11_unit_receipt (i : Fin 30) :
    rawReceipt11 (midUnitSlots11 i)=(unit11MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary11_unit_tag (i : Fin 30) (j : Fin 28) :
    rawMiddle11 (midUnitSlots11 i) j=some (midUnit11.labels i j) := by
  have hjL : j.val<(unit11MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit11OK i).length_eq.symm
  have hjR : j.val<(rawReceipt11 (midUnitSlots11 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck11 (midUnitSlots11 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary11_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 11 rawReceipt11 labels11 rawCheck11 (midUnitSlots11 i) j=
      some (unit11MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle11 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit11OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary11_bank_tag (i : Fin 15) :
    ∀ u : BankIndex (bank11 i), rawMiddle11 (bankSlots11 i) (bank11Order i u) =
      bankRawLabel (bank11OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary11_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle11 s j=some l) :
    middleRows11 x s j = middleRaw x l := by
  have hs := middle11_slot_readback s
  cases hi : decodeMiddle11 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots11 i = s at hs
    have he := ordinary11_unit_tag i j
    rw [hs,h] at he
    rw [middleRows11,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots11 i = s at hs
    have hh := ordinary11_bank_tag i ((bank11Order i).symm j)
    rw [(bank11Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows11,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary11_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 11) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle11 s j=none) :
    box (axis (11:Fin 16)) (middleRows11 x s j) (z (mark11 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle11_slot_readback s
  cases hi : decodeMiddle11 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots11 i = s at hs
    have he := ordinary11_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots11 i = s at hs
    have hh := ordinary11_bank_tag i ((bank11Order i).symm j)
    rw [(bank11Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank11Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows11_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver11 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (11 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 11)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark11 (data11.slot (by decide +kernel)) incomingFits
    (data11.mark_exterior checks11 roster (by intro u j; rfl))
    (data11.mark_fits checks11 (by decide +kernel))
    middleMatrix11 middleRows11 middle11_local
    (fun x _ => middleRows11_project x) rawMiddle11 ordinary11_readback
    (fun x z hx s j l h => raw_origin11 (middleRaw x) z (middleChart roster (midFramesFor188 11) x)
      hx.1 hx.2 s j h) ordinary11_combo

#print axioms ordinary_receiver11
end
end RectangularH3.SmallWide.Paired186.Ordinary
