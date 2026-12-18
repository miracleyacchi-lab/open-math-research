import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical10188
import PairedOrdinaryMiddle10188
import PairedOrdinaryComboRows10188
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
private theorem ordinary10_unit_receipt (i : Fin 30) :
    rawReceipt10 (midUnitSlots10 i)=(unit10MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary10_unit_tag (i : Fin 30) (j : Fin 28) :
    rawMiddle10 (midUnitSlots10 i) j=some (midUnit10.labels i j) := by
  have hjL : j.val<(unit10MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit10OK i).length_eq.symm
  have hjR : j.val<(rawReceipt10 (midUnitSlots10 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck10 (midUnitSlots10 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary10_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 10 rawReceipt10 labels10 rawCheck10 (midUnitSlots10 i) j=
      some (unit10MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle10 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit10OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary10_bank_tag (i : Fin 15) :
    ∀ u : BankIndex (bank10 i), rawMiddle10 (bankSlots10 i) (bank10Order i u) =
      bankRawLabel (bank10OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary10_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle10 s j=some l) :
    middleRows10 x s j = middleRaw x l := by
  have hs := middle10_slot_readback s
  cases hi : decodeMiddle10 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots10 i = s at hs
    have he := ordinary10_unit_tag i j
    rw [hs,h] at he
    rw [middleRows10,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots10 i = s at hs
    have hh := ordinary10_bank_tag i ((bank10Order i).symm j)
    rw [(bank10Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows10,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary10_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 10) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle10 s j=none) :
    box (axis (10:Fin 16)) (middleRows10 x s j) (z (mark10 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle10_slot_readback s
  cases hi : decodeMiddle10 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots10 i = s at hs
    have he := ordinary10_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots10 i = s at hs
    have hh := ordinary10_bank_tag i ((bank10Order i).symm j)
    rw [(bank10Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank10Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows10_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver10 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (10 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 10)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark10 (data10.slot (by decide +kernel)) incomingFits
    (data10.mark_exterior checks10 roster (by intro u j; rfl))
    (data10.mark_fits checks10 (by decide +kernel))
    middleMatrix10 middleRows10 middle10_local
    (fun x _ => middleRows10_project x) rawMiddle10 ordinary10_readback
    (fun x z hx s j l h => raw_origin10 (middleRaw x) z (middleChart roster (midFramesFor188 10) x)
      hx.1 hx.2 s j h) ordinary10_combo

#print axioms ordinary_receiver10
end
end RectangularH3.SmallWide.Paired186.Ordinary
