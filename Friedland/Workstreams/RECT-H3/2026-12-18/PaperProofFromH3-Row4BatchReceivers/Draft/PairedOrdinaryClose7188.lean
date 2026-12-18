import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical7188
import PairedOrdinaryMiddle7188
import PairedOrdinaryComboRows7188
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
private theorem ordinary7_unit_receipt (i : Fin 28) :
    rawReceipt7 (midUnitSlots7 i)=(unit7MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary7_unit_tag (i : Fin 28) (j : Fin 28) :
    rawMiddle7 (midUnitSlots7 i) j=some (midUnit7.labels i j) := by
  have hjL : j.val<(unit7MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit7OK i).length_eq.symm
  have hjR : j.val<(rawReceipt7 (midUnitSlots7 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck7 (midUnitSlots7 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary7_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 7 rawReceipt7 labels7 rawCheck7 (midUnitSlots7 i) j=
      some (unit7MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle7 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit7OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary7_bank_tag (i : Fin 17) :
    ∀ u : BankIndex (bank7 i), rawMiddle7 (bankSlots7 i) (bank7Order i u) =
      bankRawLabel (bank7OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary7_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle7 s j=some l) :
    middleRows7 x s j = middleRaw x l := by
  have hs := middle7_slot_readback s
  cases hi : decodeMiddle7 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots7 i = s at hs
    have he := ordinary7_unit_tag i j
    rw [hs,h] at he
    rw [middleRows7,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots7 i = s at hs
    have hh := ordinary7_bank_tag i ((bank7Order i).symm j)
    rw [(bank7Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows7,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary7_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 7) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle7 s j=none) :
    box (axis (7:Fin 16)) (middleRows7 x s j) (z (mark7 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle7_slot_readback s
  cases hi : decodeMiddle7 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots7 i = s at hs
    have he := ordinary7_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots7 i = s at hs
    have hh := ordinary7_bank_tag i ((bank7Order i).symm j)
    rw [(bank7Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank7Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows7_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver7 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (7 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 7)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark7 (data7.slot (by decide +kernel)) incomingFits
    (data7.mark_exterior checks7 roster (by intro u j; rfl))
    (data7.mark_fits checks7 (by decide +kernel))
    middleMatrix7 middleRows7 middle7_local
    (fun x _ => middleRows7_project x) rawMiddle7 ordinary7_readback
    (fun x z hx s j l h => raw_origin7 (middleRaw x) z (middleChart roster (midFramesFor188 7) x)
      hx.1 hx.2 s j h) ordinary7_combo

#print axioms ordinary_receiver7
end
end RectangularH3.SmallWide.Paired186.Ordinary
