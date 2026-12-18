import PairedTaggedClose188
import PairedThirdBridge188
import PairedPhysical3188
import PairedOrdinaryMiddle3188
import PairedOrdinaryComboRows3188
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
private theorem ordinary3_unit_receipt (i : Fin 32) :
    rawReceipt3 (midUnitSlots3 i)=(unit3MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

private theorem ordinary3_unit_tag (i : Fin 32) (j : Fin 28) :
    rawMiddle3 (midUnitSlots3 i) j=some (midUnit3.labels i j) := by
  have hjL : j.val<(unit3MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit3OK i).length_eq.symm
  have hjR : j.val<(rawReceipt3 (midUnitSlots3 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck3 (midUnitSlots3 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (ordinary3_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry188 3 rawReceipt3 labels3 rawCheck3 (midUnitSlots3 i) j=
      some (unit3MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle3 rawMiddle188
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit3OK i) j).1

set_option maxHeartbeats 2000000 in
private theorem ordinary3_bank_tag (i : Fin 13) :
    ∀ u : BankIndex (bank3 i), rawMiddle3 (bankSlots3 i) (bank3Order i u) =
      bankRawLabel (bank3OK i) u := by
  fin_cases i <;> decide +kernel

private theorem ordinary3_readback (x : RawVar 689 71 → ℂ)
    (s : Fin 45) (j : Fin 28) (l : Fin 689) (h : rawMiddle3 s j=some l) :
    middleRows3 x s j = middleRaw x l := by
  have hs := middle3_slot_readback s
  cases hi : decodeMiddle3 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots3 i = s at hs
    have he := ordinary3_unit_tag i j
    rw [hs,h] at he
    rw [middleRows3,hi,Sum.elim_inl,←Option.some.inj he]
  | inr i =>
    rw [hi] at hs
    change bankSlots3 i = s at hs
    have hh := ordinary3_bank_tag i ((bank3Order i).symm j)
    rw [(bank3Order i).apply_symm_apply,hs,h] at hh
    rw [middleRows3,hi,Sum.elim_inr]
    exact bank_raw_label_eval _ _ _ _ _ hh.symm

private theorem ordinary3_combo (x : RawVar 689 71 → ℂ) (z : ListOf 689 131)
    (hx : ChartsAt roster next (midFramesFor188 3) x)
    (s : Fin 45) (j : Fin 28) (h : rawMiddle3 s j=none) :
    box (axis (3:Fin 16)) (middleRows3 x s j) (z (mark3 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) (middleRaw x) z := by
  have hs := middle3_slot_readback s
  cases hi : decodeMiddle3 s with
  | inl i =>
    rw [hi] at hs
    change midUnitSlots3 i = s at hs
    have he := ordinary3_unit_tag i j
    rw [hs,h] at he
    contradiction
  | inr i =>
    rw [hi] at hs
    change bankSlots3 i = s at hs
    have hh := ordinary3_bank_tag i ((bank3Order i).symm j)
    rw [(bank3Order i).apply_symm_apply,hs,h] at hh
    generalize hk : (bank3Order i).symm j = k at hh
    rcases k with (k|k)|(k|k)
    · simp [bankRawLabel] at hh
    · exact middleRows3_bank_combo_origin x z hx s i hi j k hk
    · simp [bankRawLabel] at hh
    · simp [bankRawLabel] at hh

theorem ordinary_receiver3 :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131)
      roster next (withSplitAddress roster coreWidth tailWidth ink) (3 : Fin 16)) := by
  refine paired_certificate_of_tagged_middle roster next noFixed _
    (midFramesFor188 3)
    (show Fin 86 ⊕ Fin 45 ≃ Fin 131 from finSumFinEquiv)
    mark3 (data3.slot (by decide +kernel)) incomingFits
    (data3.mark_exterior checks3 roster (by intro u j; rfl))
    (data3.mark_fits checks3 (by decide +kernel))
    middleMatrix3 middleRows3 middle3_local
    (fun x _ => middleRows3_project x) rawMiddle3 ordinary3_readback
    (fun x z hx s j l h => raw_origin3 (middleRaw x) z (middleChart roster (midFramesFor188 3) x)
      hx.1 hx.2 s j h) ordinary3_combo

#print axioms ordinary_receiver3
end
end RectangularH3.SmallWide.Paired186.Ordinary
